import Init

/-!
Worst-tie makespan bounds for global squared-load minimizers. Wave 5A.
Standalone natural and exact rational input. Replay after timing isolation:
  cd /Users/joan/math-lab && lake env lean /Users/joan/logistics-opt-lab/blitz_20261210/astra_5a_l2_m4_exact_and_pub10/L2M4AndM6.lean
The scheduling interface and the three-machine predecessor proof are from Wave 3A.
The bounded-table and integer quadratic lemmas are from Wave 4.
-/
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

namespace L2

/-- Only indices below the length of the job list contribute. -/
abbrev Schedule (m : Nat) := Nat → Fin m

/-- Jobs of original size p / denominator have natural numerator p. -/
structure RationalJobs where
  numerators : List Nat
  denominator : Nat
  positive : 0 < denominator

def load {m : Nat} : List Nat → Schedule m → Fin m → Nat
  | [], _, _ => 0
  | p :: ps, s, i =>
    (if s 0 = i then p else 0) + load ps (fun n => s (n + 1)) i

def sumF : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumF n (fun i => f i.succ)

def maxF : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => max (f 0) (maxF n (fun i => f i.succ))

def energy {m : Nat} (jobs : List Nat) (s : Schedule m) : Nat :=
  sumF m (fun i => load jobs s i * load jobs s i)
def makespan {m : Nat} (jobs : List Nat) (s : Schedule m) : Nat :=
  maxF m (load jobs s)

def QMin {m : Nat} (jobs : List Nat) (s : Schedule m) : Prop :=
  ∀ t : Schedule m, energy jobs s ≤ energy jobs t
def CMin {m : Nat} (jobs : List Nat) (s : Schedule m) : Prop :=
  ∀ t : Schedule m, makespan jobs s ≤ makespan jobs t

theorem sumF_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumF n f = sumF n g := by rw [show f = g from funext h]

theorem sumF_add (n : Nat) (f g : Fin n → Nat) :
    sumF n (fun i => f i + g i) = sumF n f + sumF n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumF]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sumF_const (n c : Nat) : sumF n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumF]
  | succ n ih => simp [sumF, ih, Nat.succ_mul, Nat.add_comm]

theorem sumF_scale (n a : Nat) (f : Fin n → Nat) :
    sumF n (fun i => a*f i) = a*sumF n f := by
  induction n with
  | zero => simp [sumF]
  | succ n ih =>
    simp only [sumF, Nat.mul_add]
    rw [ih (fun i => f i.succ)]

theorem sumF_mono (n : Nat) {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumF n f ≤ sumF n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem sumF_single (n : Nat) (a : Fin n) (p : Nat) :
    sumF n (fun i => if a = i then p else 0) = p := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) a
    · have h (k : Fin n) : (0 : Fin (n+1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [sumF, h, sumF_const]
    · simp [sumF, Fin.succ_ne_zero, ih]

theorem le_maxF (n : Nat) (f : Fin n → Nat) (i : Fin n) :
    f i ≤ maxF n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (Nat.le_max_left _ _) (fun j => ?_) i
    exact Nat.le_trans (ih (fun k => f k.succ) j) (Nat.le_max_right _ _)

theorem load_le_makespan {m : Nat} (jobs : List Nat) (s : Schedule m) (i : Fin m) :
    load jobs s i ≤ makespan jobs s := le_maxF m _ i

theorem sum_load {m : Nat} (jobs : List Nat) (s : Schedule m) :
    sumF m (load jobs s) = jobs.sum := by
  induction jobs generalizing s with
  | nil =>
    change sumF m (fun _ => 0) = 0
    simp [sumF_const]
  | cons p ps ih =>
    change sumF m (fun i => (if s 0 = i then p else 0) +
      load ps (fun n => s (n+1)) i) = p + ps.sum
    rw [sumF_add, sumF_single, ih]

/-- A natural-valued objective attains a minimum under any nonempty constraint. -/
theorem objective_min_exists {α : Type} (P : α → Prop) (cost : α → Nat)
    (start : α) (admissible : P start) :
    ∃ x, P x ∧ ∀ t, P t → cost x ≤ cost t := by
  classical
  suffices search : ∀ n : Nat, ∀ x, P x → cost x = n →
      ∃ z, P z ∧ ∀ t, P t → cost z ≤ cost t by
    exact search (cost start) start admissible rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hn
    by_cases lower : ∃ t, P t ∧ cost t < n
    · obtain ⟨t, ht, lt⟩ := lower
      exact ih (cost t) lt t ht rfl
    · refine ⟨x, hx, fun t ht => ?_⟩
      have h : ¬ cost t < n := fun lt => lower ⟨t, ht, lt⟩
      omega

theorem cap_min_exists {m : Nat} (jobs : List Nat) (cap : Nat) (start : Schedule m)
    (ok : makespan jobs start ≤ cap) :
    ∃ y : Schedule m, makespan jobs y ≤ cap ∧
      ∀ t : Schedule m, makespan jobs t ≤ cap → energy jobs y ≤ energy jobs t :=
  objective_min_exists (fun t => makespan jobs t ≤ cap) (energy jobs) start ok

theorem makespan_min_exists {m : Nat} (jobs : List Nat) (start : Schedule m) :
    ∃ y : Schedule m, CMin jobs y := by
  obtain ⟨y, _, h⟩ := objective_min_exists (fun _ : Schedule m => True)
    (makespan jobs) start trivial
  exact ⟨y, fun t => h t trivial⟩

theorem energy_min_exists {m : Nat} (jobs : List Nat) (start : Schedule m) :
    ∃ y : Schedule m, QMin jobs y := by
  obtain ⟨y, _, h⟩ := objective_min_exists (fun _ : Schedule m => True)
    (energy jobs) start trivial
  exact ⟨y, fun t => h t trivial⟩

/-- Intersection of the machines of two arbitrary feasible assignments. -/
def cell {m : Nat} : List Nat → Schedule m → Schedule m → Fin m → Fin m → Nat
  | [], _, _, _, _ => 0
  | p :: ps, y, x, i, j =>
    (if y 0 = i then (if x 0 = j then p else 0) else 0) +
    cell ps (fun n => y (n+1)) (fun n => x (n+1)) i j

def tableLoad {m : Nat} (w : Fin m → Fin m → Nat)
    (d : Fin m → Fin m → Fin m) (k : Fin m) : Nat :=
  sumF m (fun i => sumF m (fun j => if d i j = k then w i j else 0))

theorem tableLoad_add {m : Nat} (v w : Fin m → Fin m → Nat)
    (d : Fin m → Fin m → Fin m) (k : Fin m) :
    tableLoad (fun i j => v i j + w i j) d k =
      tableLoad v d k + tableLoad w d k := by
  unfold tableLoad
  rw [← sumF_add]
  apply sumF_congr
  intro i
  rw [← sumF_add]
  apply sumF_congr
  intro j
  by_cases e : d i j = k <;> simp [e]

private theorem tableLoad_single {m : Nat} (a b : Fin m) (p : Nat)
    (d : Fin m → Fin m → Fin m) (k : Fin m) :
    tableLoad (fun i j => if a = i then (if b = j then p else 0) else 0) d k =
      (if d a b = k then p else 0) := by
  unfold tableLoad
  calc
    _ = sumF m (fun i => if a = i then (if d a b = k then p else 0) else 0) := by
      apply sumF_congr
      intro i
      by_cases hi : a = i
      · subst i
        simp only [if_pos rfl]
        rw [← sumF_single m b (if d a b = k then p else 0)]
        apply sumF_congr
        intro j
        by_cases hj : b = j
        · subst j
          simp
        · simp [hj]
      · simp [hi, sumF_const]
    _ = _ := sumF_single m a _

theorem pullback_load {m : Nat} (jobs : List Nat) (y x : Schedule m)
    (d : Fin m → Fin m → Fin m) (k : Fin m) :
    load jobs (fun n => d (y n) (x n)) k = tableLoad (cell jobs y x) d k := by
  induction jobs generalizing y x with
  | nil => simp [load, cell, tableLoad, sumF_const]
  | cons p ps ih =>
    change (if d (y 0) (x 0) = k then p else 0) +
      load ps (fun n => d (y (n+1)) (x (n+1))) k =
      tableLoad (fun i j => (if y 0 = i then (if x 0 = j then p else 0) else 0) +
        cell ps (fun n => y (n+1)) (fun n => x (n+1)) i j) d k
    rw [tableLoad_add, tableLoad_single, ih (fun n => y (n+1)) (fun n => x (n+1))]

theorem row_load {m : Nat} (jobs : List Nat) (y x : Schedule m) (k : Fin m) :
    load jobs y k = tableLoad (cell jobs y x) (fun i _ => i) k :=
  pullback_load jobs y x (fun i _ => i) k

theorem col_load {m : Nat} (jobs : List Nat) (y x : Schedule m) (k : Fin m) :
    load jobs x k = tableLoad (cell jobs y x) (fun _ j => j) k :=
  pullback_load jobs y x (fun _ j => j) k

private theorem two_sorted (u v a b : Nat) (hab : b ≤ a)
    (mass : u+v = a+b) (q : u*u+v*v ≤ a*a+b*b) : u ≤ a := by
  by_cases h : u ≤ a
  · exact h
  · have hadd := Nat.exists_eq_add_of_le (show a+1 ≤ u by omega)
    obtain ⟨d, hd⟩ := hadd
    have hb : b = v+(d+1) := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hab
    rw [hd, he, hb] at q
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.mul_comm] at q
    omega

theorem two_comparison (u v a b : Nat) (mass : u+v = a+b)
    (q : u*u+v*v ≤ a*a+b*b) : max u v ≤ max a b := by
  apply Nat.max_le_of_le_of_le
  · by_cases order : b ≤ a
    · rw [Nat.max_eq_left order]
      exact two_sorted u v a b order mass q
    · rw [Nat.max_eq_right (show a ≤ b by omega)]
      exact two_sorted u v b a (by omega) (by omega) (by omega)
  · by_cases order : b ≤ a
    · rw [Nat.max_eq_left order]
      exact two_sorted v u a b order (by omega) (by omega)
    · rw [Nat.max_eq_right (show a ≤ b by omega)]
      exact two_sorted v u b a (by omega) (by omega) (by omega)

theorem twoMachineUpper (jobs : List Nat) (x : Schedule 2) (hx : QMin jobs x) :
    CMin jobs x := by
  intro t
  have mass := (sum_load jobs x).trans (sum_load jobs t).symm
  have q := hx t
  simp only [energy, sumF, Nat.add_zero] at q mass
  simp only [makespan, maxF, Nat.max_zero]
  exact two_comparison _ _ _ _ mass q

def weight : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | p :: ps, mark =>
    (if mark 0 then p else 0) + weight ps (fun n => mark (n+1))

def redirect {m : Nat} (s : Schedule m) (mark : Nat → Bool) (b : Fin m) : Schedule m :=
  fun n => if mark n then b else s n

theorem transfer_balance {m : Nat} (jobs : List Nat) (s : Schedule m)
    (a b : Fin m) (mark : Nat → Bool) (inside : ∀ n, mark n = true → s n = a)
    (k : Fin m) :
    load jobs (redirect s mark b) k + (if a = k then weight jobs mark else 0) =
      load jobs s k + (if b = k then weight jobs mark else 0) := by
  induction jobs generalizing s mark with
  | nil => simp [load, weight]
  | cons p ps ih =>
    have tail := ih (fun n => s (n+1)) (fun n => mark (n+1))
      (fun n hn => inside (n+1) hn)
    unfold redirect at tail
    cases hm : mark 0 with
    | false =>
      by_cases ha : a = k <;> by_cases hb : b = k <;>
        simp [load, weight, redirect, hm, ha, hb] at * <;> omega
    | true =>
      have hs := inside 0 hm
      by_cases ha : a = k <;> by_cases hb : b = k <;>
        simp [load, weight, redirect, hm, hs, ha, hb] at * <;> omega

theorem maxF_le (n : Nat) (f : Fin n → Nat) (cap : Nat) (h : ∀ i, f i ≤ cap) :
    maxF n f ≤ cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact Nat.max_le_of_le_of_le (h 0) (ih (fun i => f i.succ) (fun k => h k.succ))

theorem sumF_replace_two {n : Nat} (f g : Fin n → Nat) (a b : Fin n)
    (ne : a ≠ b) (same : ∀ k, a ≠ k → b ≠ k → f k = g k) :
    sumF n g + f a + f b = sumF n f + g a + g b := by
  have point (k : Fin n) :
      g k + (if a = k then f a else 0) + (if b = k then f b else 0) =
        f k + (if a = k then g a else 0) + (if b = k then g b else 0) := by
    by_cases ha : a = k
    · subst k
      simp [Ne.symm ne, Nat.add_comm]
    · by_cases hb : b = k
      · subst k
        simp [ne, Nat.add_comm]
      · simp [ha, hb, same k ha hb]
  have h := sumF_congr point
  simpa only [sumF_add, sumF_single] using h

theorem capped_change_bound {m : Nat} (jobs : List Nat) (s t : Schedule m) (cap : Nat)
    (ok : makespan jobs s ≤ cap)
    (best : ∀ t : Schedule m, makespan jobs t ≤ cap → energy jobs s ≤ energy jobs t)
    (a b : Fin m) (d : Nat) (ne : a ≠ b) (pos : 0 < d)
    (src : load jobs t a + d = load jobs s a)
    (dst : load jobs t b = load jobs s b + d)
    (other : ∀ k, a ≠ k → b ≠ k → load jobs t k = load jobs s k) :
    load jobs s a ≤ load jobs s b + d := by
  by_cases claim : load jobs s a ≤ load jobs s b + d
  · exact claim
  exfalso
  have sa := Nat.le_trans (load_le_makespan jobs s a) ok
  have feasible : makespan jobs t ≤ cap := by
    apply maxF_le
    intro k
    by_cases ha : a = k
    · subst k
      omega
    · by_cases hb : b = k
      · subst k
        omega
      · rw [other k ha hb]
        exact Nat.le_trans (load_le_makespan jobs s k) ok
  have qbound := best t feasible
  have sameSq := sumF_replace_two (fun k => load jobs s k * load jobs s k)
    (fun k => load jobs t k * load jobs t k) a b ne
    (fun k ha hb => by rw [other k ha hb])
  change energy jobs t + load jobs s a * load jobs s a + load jobs s b * load jobs s b =
    energy jobs s + load jobs t a * load jobs t a + load jobs t b * load jobs t b at sameSq
  have strict := Nat.mul_lt_mul_of_pos_left
    (show load jobs s b < load jobs t a by omega) pos
  rw [← src, dst] at sameSq
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm] at sameSq strict
  omega

/-- All marked indices belong to a, hence form one freely transferable subset. -/
theorem capped_transfer {m : Nat} (jobs : List Nat) (s : Schedule m) (cap : Nat)
    (ok : makespan jobs s ≤ cap)
    (best : ∀ t : Schedule m, makespan jobs t ≤ cap → energy jobs s ≤ energy jobs t)
    (a b : Fin m) (mark : Nat → Bool) (inside : ∀ n, mark n = true → s n = a)
    (pos : 0 < weight jobs mark) :
    load jobs s a ≤ load jobs s b + weight jobs mark := by
  by_cases ne : a = b
  · subst b
    omega
  let t := redirect s mark b
  have balance (k : Fin m) := transfer_balance jobs s a b mark inside k
  have src : load jobs t a + weight jobs mark = load jobs s a := by
    simpa [t, Ne.symm ne] using balance a
  have dst : load jobs t b = load jobs s b + weight jobs mark := by
    simpa [t, ne] using balance b
  have other (k : Fin m) (ha : a ≠ k) (hb : b ≠ k) : load jobs t k = load jobs s k := by
    simpa [t, ha, hb] using balance k
  exact capped_change_bound jobs s t cap ok best a b _ ne pos src dst other

theorem global_transfer {m : Nat} (jobs : List Nat) (s : Schedule m) (best : QMin jobs s)
    (a b : Fin m) (mark : Nat → Bool) (inside : ∀ n, mark n = true → s n = a)
    (pos : 0 < weight jobs mark) :
    load jobs s a ≤ load jobs s b + weight jobs mark :=
  capped_transfer jobs s (makespan jobs s) (Nat.le_refl _) (fun t _ => best t)
    a b mark inside pos

theorem weight_cell {m : Nat} (jobs : List Nat) (y x : Schedule m) (a b : Fin m) :
    weight jobs (fun n => decide (y n = a ∧ x n = b)) = cell jobs y x a b := by
  induction jobs generalizing y x with
  | nil => rfl
  | cons p ps ih =>
    simp only [weight, cell, ih (fun n => y (n+1)) (fun n => x (n+1))]
    by_cases h : y 0 = a <;> by_cases k : x 0 = b <;> simp [h, k]

end L2

namespace L2
/-- Every load is zero or includes an entire job at least as large as floor. -/
theorem load_floor {m : Nat} (jobs : List Nat) (s : Schedule m) (i : Fin m)
    (floor : Nat) (small : jobs.all (fun p => decide (floor ≤ p)) = true) :
    load jobs s i = 0 ∨ floor ≤ load jobs s i := by
  induction jobs generalizing s with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    have both : floor ≤ p ∧ ps.all (fun v => decide (floor ≤ v)) = true := by
      simpa using small
    have tail := ih (fun n => s (n+1)) both.2
    by_cases h : s 0 = i <;> simp only [load, h, if_true, if_false] <;> omega

theorem first_load_gap {m : Nat} (B : Nat) (ps : List Nat) (s : Schedule m) (k : Nat)
    (small : ps.all (fun p => decide (k ≤ p)) = true) :
    load (B :: ps) s (s 0) = B ∨ B+k ≤ load (B :: ps) s (s 0) := by
  have h := load_floor ps (fun n => s (n+1)) (s 0) k small
  simp only [load, ite_true]
  omega

theorem tangent (c x : Nat) : 2*c*x ≤ x*x+c*c := by
  by_cases h : c ≤ x
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add]
    have hcd : d * c = c * d := Nat.mul_comm d c
    omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show x ≤ c by omega)
    rw [hd]
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add]
    have hxd : d * x = x * d := Nat.mul_comm d x
    omega

/-- Discrete supporting-plane certificate with one distinguished coordinate. -/
theorem center_bound {m : Nat} (jobs : List Nat) (s : Schedule m) (a : Fin m) (c d : Nat)
    (bonus : 2*c*load jobs s a+d ≤ load jobs s a*load jobs s a+c*c) :
    2*c*jobs.sum+d ≤ energy jobs s+m*(c*c) := by
  have point (i : Fin m) :
      2*c*load jobs s i+(if a=i then d else 0) ≤ load jobs s i*load jobs s i+c*c := by
    by_cases h : a = i
    · subst i
      simpa using bonus
    · simpa [h] using tangent c (load jobs s i)
  have agg := sumF_mono m point
  simpa only [sumF_add, sumF_const, sumF_single, sumF_scale, sum_load, energy] using agg

theorem cap_slack {m : Nat} (jobs : List Nat) (s : Schedule m) (a : Fin m) (cap d : Nat)
    (bounds : ∀ i, load jobs s i ≤ cap) (bonus : load jobs s a+d ≤ cap) :
    jobs.sum+d ≤ m*cap := by
  have point (i : Fin m) : load jobs s i+(if a=i then d else 0) ≤ cap := by
    by_cases h : a = i
    · subst i
      simpa using bonus
    · simpa [h] using bounds i
  have agg := sumF_mono m point
  simpa only [sumF_add, sumF_const, sumF_single, sum_load] using agg

/-- A list of concrete machine choices, with arbitrary zero padding. -/
def choices {m : Nat} (labels : List (Fin (m+1))) : Schedule (m+1) :=
  fun i => labels[i]?.getD 0

/-- The large job is either a singleton or has at least k units of company.
Use a different supporting plane in those two cases. All numeric premises in
the concrete instances below are proved by kernel arithmetic. -/
theorem witness_bounds {m : Nat} (B : Nat) (ps : List Nat)
    (k C E c₀ d₀ c₁ d₁ slack : Nat)
    (small : ps.all (fun p => decide (k ≤ p)) = true)
    (crit : C ≤ B+k) (spare : B+slack ≤ C-1)
    (capacity : m*(C-1) < (B+ps.sum)+slack)
    (tangent₀ : 2*c₀*B+d₀ ≤ B*B+c₀*c₀)
    (tangent₁ : ∀ t : Nat, B+k ≤ t → 2*c₁*t+d₁ ≤ t*t+c₁*c₁)
    (cost₀ : E+m*(c₀*c₀) ≤ 2*c₀*(B+ps.sum)+d₀)
    (cost₁ : E+m*(c₁*c₁) ≤ 2*c₁*(B+ps.sum)+d₁)
    (s : Schedule m) : C ≤ makespan (B::ps) s ∧ E ≤ energy (B::ps) s := by
  have gap := first_load_gap B ps s k small
  constructor
  · by_cases h : C ≤ makespan (B::ps) s
    · exact h
    · have bounded (i : Fin m) : load (B::ps) s i ≤ C-1 := by
        have := load_le_makespan (B::ps) s i
        omega
      rcases gap with alone | shares
      · have z := cap_slack (B::ps) s (s 0) (C-1) slack bounded (by omega)
        simp only [List.sum_cons] at z
        omega
      · have := bounded (s 0)
        omega
  · rcases gap with alone | shares
    · have z := center_bound (B::ps) s (s 0) c₀ d₀ (by rwa [alone])
      simp only [List.sum_cons] at z
      omega
    · have z := center_bound (B::ps) s (s 0) c₁ d₁ (tangent₁ _ shares)
      simp only [List.sum_cons] at z
      omega

/-- Each row gives the worst exhibited quadratic-optimal assignment, a
makespan-optimal assignment, and the exact two objectives of the witnesses. -/
def Witness {m : Nat} (jobs : List Nat) (high capped : Schedule m) (H C E : Nat) : Prop :=
  QMin jobs high ∧ CMin jobs capped ∧ makespan jobs high = H ∧
    makespan jobs capped = C ∧ energy jobs high = E

private theorem realize {m : Nat} (jobs : List Nat) (x y : Schedule m) (H C E : Nat)
    (bounds : ∀ t : Schedule m, C ≤ makespan jobs t ∧ E ≤ energy jobs t)
    (hx : makespan jobs x = H) (hy : makespan jobs y = C) (he : energy jobs x = E) :
    Witness jobs x y H C E :=
  ⟨fun t => by rw [he]; exact (bounds t).2,
   fun t => by rw [hy]; exact (bounds t).1, hx, hy, he⟩

namespace fourTie

def jobs : List Nat := [7,5,5,4,4,3,3,3]
def high : Schedule 4 := choices [0,1,2,3,3,0,1,2]
def capped : Schedule 4 := choices [0,1,2,1,2,3,3,3]

theorem bounds (s : Schedule 4) : 9 ≤ makespan jobs s ∧ 292 ≤ energy jobs s := by
  refine witness_bounds (m := 4) 7 [5,5,4,4,3,3,3] 3 9 292 9 4 8 4 1
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide) s
  intro t h
  have line := tangent 10 t
  omega

theorem certificate : Witness jobs high capped 10 9 292 :=
  realize jobs high capped 10 9 292 bounds (by decide) (by decide) (by decide)

theorem capped_also_quadratic : QMin jobs capped := by
  intro t
  rw [show energy jobs capped = 292 by decide]
  exact (bounds t).2

end fourTie

namespace fiveTie

def jobs : List Nat := [19,14,14,12,12,10,10,8,8,8]
def high : Schedule 5 := choices [0,1,2,3,4,3,4,0,1,2]
def capped : Schedule 5 := choices [0,1,2,3,3,1,2,4,4,4]

theorem bounds (s : Schedule 5) : 24 ≤ makespan jobs s ∧ 2665 ≤ energy jobs s := by
  refine witness_bounds (m := 5) 19 [14,14,12,12,10,10,8,8,8] 8 24 2665 24 25 22 25 4
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide) s
  intro t h
  have line := tangent 27 t
  omega

theorem certificate : Witness jobs high capped 27 24 2665 :=
  realize jobs high capped 27 24 2665 bounds (by decide) (by decide) (by decide)

theorem capped_also_quadratic : QMin jobs capped := by
  intro t
  rw [show energy jobs capped = 2665 by decide]
  exact (bounds t).2

end fiveTie

end L2

namespace L2
namespace Three

private abbrev I := Fin 3
private abbrev V := I → Nat
private abbrev W := I → I → Nat

private theorem indices (i : I) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have v : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases v with v | v | v
  · exact Or.inl (Fin.ext v)
  · exact Or.inr (Or.inl (Fin.ext v))
  · exact Or.inr (Or.inr (Fin.ext v))

private def row (w : W) (i : I) := w i 0 + w i 1 + w i 2
private def col (w : W) (j : I) := w 0 j + w 1 j + w 2 j

private theorem row_eq (jobs : List Nat) (y x : Schedule 3) (i : I) :
    load jobs y i = row (cell jobs y x) i := by
  rw [row_load jobs y x i]
  rcases indices i with e | e | e <;> subst i <;>
    simp +decide [row, tableLoad, sumF, Nat.add_assoc]

private theorem col_eq (jobs : List Nat) (y x : Schedule 3) (i : I) :
    load jobs x i = col (cell jobs y x) i := by
  rw [col_load jobs y x i]
  rcases indices i with e | e | e <;> subst i <;>
    simp +decide [col, tableLoad, sumF, Nat.add_assoc]

private def sorted (v : V) := v 2 ≤ v 1 ∧ v 1 ≤ v 0

private theorem exhaustive3 : ∀ a b c i : I,
    a ≠ b ∧ a ≠ c ∧ b ≠ c → i = a ∨ i = b ∨ i = c := by decide

private theorem reorder (v : V) (a b c : I) (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    v a*v a + (v b*v b + (v c*v c + 0)) = v 0*v 0 + (v 1*v 1 + (v 2*v 2 + 0)) ∧
    max (v a) (max (v b) (max (v c) 0)) = max (v 0) (max (v 1) (max (v 2) 0)) := by
  rcases indices a with e|e|e <;> subst a <;> rcases indices b with e|e|e <;> subst b <;>
    rcases indices c with e|e|e <;> subst c <;>
    simp_all +decide [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      Nat.max_comm, Nat.max_left_comm, Nat.max_assoc]

private theorem rename_load (jobs : List Nat) (s : Schedule 3) (f : I → I)
    (inj : ∀ i j, f i = f j → i = j) (i : I) :
    load jobs (fun n => f (s n)) (f i) = load jobs s i := by
  induction jobs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    have e : f (s 0) = f i ↔ s 0 = i := ⟨inj _ _, congrArg f⟩
    simp only [load, e, ih (fun n => s (n+1))]

private theorem sort_schedule (jobs : List Nat) (s : Schedule 3) :
    ∃ t : Schedule 3, sorted (load jobs t) ∧ energy jobs t = energy jobs s ∧
      makespan jobs t = makespan jobs s := by
  let v := load jobs s
  have place (a b c : I) (abc : a ≠ b ∧ a ≠ c ∧ b ≠ c)
      (ord : v c ≤ v b ∧ v b ≤ v a) :
      ∃ t : Schedule 3, sorted (load jobs t) ∧ energy jobs t = energy jobs s ∧
        makespan jobs t = makespan jobs s := by
    let f (i : I) : I := if i = a then 0 else if i = b then 1 else 2
    have ba := Ne.symm abc.1
    have ca := Ne.symm abc.2.1
    have cb := Ne.symm abc.2.2
    have inj (i j : I) : f i = f j → i = j := by
      rcases exhaustive3 a b c i abc with e|e|e <;> subst i <;>
        rcases exhaustive3 a b c j abc with e|e|e <;> subst j <;> simp_all +decide [f]
    let t : Schedule 3 := fun n => f (s n)
    have e0 : load jobs t 0 = v a := by
      simpa [t, f, v] using rename_load jobs s f inj a
    have e1 : load jobs t 1 = v b := by
      simpa [t, f, v, Ne.symm abc.1] using rename_load jobs s f inj b
    have e2 : load jobs t 2 = v c := by
      simpa [t, f, v, Ne.symm abc.2.1, Ne.symm abc.2.2] using rename_load jobs s f inj c
    refine ⟨t, by simpa [sorted, e0, e1, e2] using ord, ?_⟩
    change load jobs t 0 * load jobs t 0 + (load jobs t 1 * load jobs t 1 +
      (load jobs t 2 * load jobs t 2 + 0)) = v 0*v 0 + (v 1*v 1 + (v 2*v 2 + 0)) ∧
      max (load jobs t 0) (max (load jobs t 1) (max (load jobs t 2) 0)) =
      max (v 0) (max (v 1) (max (v 2) 0))
    rw [e0, e1, e2]
    exact reorder v a b c abc
  by_cases a : v 1 ≤ v 0
  · by_cases b : v 2 ≤ v 1
    · exact place 0 1 2 (by decide) ⟨b,a⟩
    · by_cases c : v 2 ≤ v 0
      · exact place 0 2 1 (by decide) (by constructor <;> omega)
      · exact place 2 0 1 (by decide) (by constructor <;> omega)
  · by_cases b : v 2 ≤ v 0
    · exact place 1 0 2 (by decide) (by constructor <;> omega)
    · by_cases c : v 2 ≤ v 1
      · exact place 1 2 0 (by decide) (by constructor <;> omega)
      · exact place 2 1 0 (by decide) (by constructor <;> omega)

private theorem locked (jobs : List Nat) (s t : Schedule 3) (K : Nat)
    (under : makespan jobs s ≤ K)
    (best : makespan jobs t ≤ K → energy jobs s ≤ energy jobs t)
    (i j : I) (ne : i ≠ j)
    (other : ∀ k, i ≠ k → j ≠ k → load jobs t k = load jobs s k) :
    load jobs t j ≤ load jobs s j ∨ load jobs s i ≤ load jobs t j := by
  by_cases lo : load jobs t j ≤ load jobs s j
  · exact Or.inl lo
  right
  by_cases hi : load jobs s i ≤ load jobs t j
  · exact hi
  exfalso
  have m := sumF_replace_two (load jobs s) (load jobs t) i j ne
    (fun k a b => (other k a b).symm)
  rw [sum_load, sum_load] at m
  have cap (k : I) : load jobs s k ≤ K :=
    Nat.le_trans (load_le_makespan jobs s k) under
  have ok : makespan jobs t ≤ K := by
    apply maxF_le
    intro k
    by_cases ei : i = k
    · subst k; have := cap i; omega
    · by_cases ej : j = k
      · subst k; have := cap i; omega
      · rw [other k ei ej]; exact cap k
  have q := best ok
  have sq := sumF_replace_two (fun k => load jobs s k * load jobs s k)
    (fun k => load jobs t k * load jobs t k) i j ne
    (fun k a b => by rw [other k a b])
  change energy jobs t + _ + _ = energy jobs s + _ + _ at sq
  have two := two_comparison (load jobs s i) (load jobs s j)
    (load jobs t i) (load jobs t j) (by omega) (by omega)
  omega

private def rowMove (i j : I) (complement : Bool) (a b : I) : I :=
  if a = i ∧ b = j then 2
  else if a = 2 ∧ complement = true ∧ b ≠ j then i else a

private theorem row_move (jobs : List Nat) (y x : Schedule 3) (K : Nat)
    (under : makespan jobs y ≤ K)
    (best : ∀ t : Schedule 3, makespan jobs t ≤ K → energy jobs y ≤ energy jobs t)
    (i j : I) (ni : i ≠ 2) (complement : Bool) :
    let w := cell jobs y x
    let newLight := w i j + (if complement then w 2 j else row w 2)
    newLight ≤ row w 2 ∨ row w i ≤ newLight := by
  let d := rowMove i j complement
  let t : Schedule 3 := fun n => d (y n) (x n)
  have changeLoad (k : I) : load jobs t k = tableLoad (cell jobs y x) d k :=
    pullback_load jobs y x d k
  have same (k : I) (hi : i ≠ k) (hk : (2 : I) ≠ k) : load jobs t k = load jobs y k := by
    rw [changeLoad, row_eq jobs y x k]
    rcases indices i with rfl | rfl | rfl <;> rcases indices k with rfl | rfl | rfl <;>
      rcases indices j with rfl | rfl | rfl <;> cases complement <;>
      first | exact absurd rfl hi | exact absurd rfl hk | exact absurd rfl ni |
        (simp only [d, rowMove, tableLoad, sumF, row]; simp +decide; try omega)
  have light : load jobs t 2 = cell jobs y x i j +
      (if complement then cell jobs y x 2 j else row (cell jobs y x) 2) := by
    rw [changeLoad]
    rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
      cases complement <;>
      first | exact absurd rfl ni |
        (simp only [d, rowMove, tableLoad, sumF, row]; simp +decide; try omega)
  have h := locked jobs y t K under (best t) i 2 ni same
  rw [light, row_eq jobs y x 2, row_eq jobs y x i] at h
  exact h

private def colSwap (i j : I) (a b : I) : I :=
  if a = i ∧ b = 0 then j else if a = i ∧ b = j then 0 else b

private theorem column_swap (jobs : List Nat) (y x : Schedule 3) (opt : QMin jobs x)
    (i j : I) (nj : (0 : I) ≠ j) :
    let w := cell jobs y x
    w i 0 ≤ w i j ∨ col w 0 + w i j ≤ col w j + w i 0 := by
  let d := colSwap i j
  let t : Schedule 3 := fun n => d (y n) (x n)
  have changeLoad (k : I) : load jobs t k = tableLoad (cell jobs y x) d k :=
    pullback_load jobs y x d k
  have same (k : I) (ha : (0 : I) ≠ k) (hb : j ≠ k) : load jobs t k = load jobs x k := by
    rw [changeLoad, col_eq jobs y x k]
    rcases indices i with rfl | rfl | rfl <;> rcases indices k with rfl | rfl | rfl <;>
      rcases indices j with rfl | rfl | rfl <;>
      first | exact absurd rfl ha | exact absurd rfl hb | exact absurd rfl nj |
        (simp only [d, colSwap, tableLoad, sumF, col]; simp +decide; try omega)
  have target : load jobs t j + cell jobs y x i j = col (cell jobs y x) j + cell jobs y x i 0 := by
    rw [changeLoad]
    rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
      first | exact absurd rfl nj |
        (simp only [d, colSwap, tableLoad, sumF, col]; simp +decide; try omega)
  have h := locked jobs x t (makespan jobs x) (Nat.le_refl _) (fun _ => opt t) 0 j nj same
  rw [col_eq jobs y x 0, col_eq jobs y x j] at h
  dsimp only
  omega

private theorem geometryInt (a b c X Y Z : Int) (ab : b ≤ a) (bc : c ≤ b)
    (over : a < X) (mass : X+Y+Z = a+b+c)
    (en : X*X+Y*Y+Z*Z ≤ a*a+b*b+c*c) :
    3*(X-a) ≤ b-c ∧ c < Z := by
  have yEq : Y = a+b+c-X-Z := by omega
  constructor
  · by_cases h : 3*(X-a) ≤ b-c
    · exact h
    · exfalso
      have prod := Int.mul_pos (show 0 < 3*(X-a)-(b-c) by omega)
        (show 0 < X-a+(b-c) by omega)
      have cross := Int.mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ X-a by omega)
      have sq := Int.sq_nonneg (Y-Z)
      have identity :
          2*((X*X+Y*Y+Z*Z)-(a*a+b*b+c*c)) =
          (3*(X-a)-(b-c))*(X-a+(b-c)) + 4*((a-b)*(X-a)) + (Y-Z)^2 := by
        rw [yEq]
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] <;> grind only
      omega
  · by_cases h : c < Z
    · exact h
    · exfalso
      have pa := Int.mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ X-a by omega)
      have pb := Int.mul_nonneg (show 0 ≤ b-c by omega) (show 0 ≤ c-Z by omega)
      have da := Int.mul_pos (show 0 < X-a by omega) (show 0 < X-a by omega)
      have db := Int.sq_nonneg (Y-b)
      have dc := Int.sq_nonneg (Z-c)
      have identity :
          (X*X+Y*Y+Z*Z)-(a*a+b*b+c*c) =
          2*((a-b)*(X-a) + (b-c)*(c-Z)) +
            (X-a)*(X-a) + (Y-b)^2 + (Z-c)^2 := by
        rw [yEq]
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] <;> grind only
      omega

private theorem geometry (a b c X Y Z : Nat) (ab : b ≤ a) (bc : c ≤ b)
    (over : a < X) (mass : X+Y+Z = a+b+c)
    (en : X*X+Y*Y+Z*Z ≤ a*a+b*b+c*c) :
    3*X+c ≤ 3*a+b ∧ c < Z := by
  have en' := Int.ofNat_le.mpr en
  simp only [Int.natCast_add, Int.natCast_mul] at en'
  have h := geometryInt (a : Int) b c X Y Z (by omega) (by omega) (by omega) (by omega) en'
  omega

-- A strict 13/12 violation forces both non-peak entries of each heavy row
-- to exceed one quarter of the capped makespan. These two global swaps
-- then bound the peak entry by one third of its own row.
private theorem peak_third (a b c X Y Z h q r s : Nat)
    (cap : h ≤ a) (hb : b ≤ h) (rowSum : q+r+s = h)
    (large : 13*a < 12*X) (budget : 3*X+c ≤ 3*a+b)
    (mass : X+Y+Z = a+b+c) (rise : c < Z) (yz : Z ≤ Y) (ba : b ≤ a)
    (rj : h ≤ c+r) (sj : h ≤ c+s)
    (s1 : q ≤ r ∨ X+r ≤ Y+q) (s2 : q ≤ s ∨ X+s ≤ Z+q) : 3*q ≤ h := by
  have gap : a + 4*c < 4*b := by omega
  have wide : a + 4*Z < 4*X := by omega
  have mid : a + 6*Y < 6*X := by omega
  have qs : q ≤ s := by rcases s2 with t|t <;> omega
  rcases s1 with t|t <;> omega

private theorem bound_sorted (jobs : List Nat) (y x : Schedule 3) (K : Nat)
    (ok : makespan jobs y ≤ K)
    (best : ∀ t : Schedule 3, makespan jobs t ≤ K → energy jobs y ≤ energy jobs t)
    (opt : QMin jobs x) (ys : sorted (load jobs y)) (xs : sorted (load jobs x)) :
    12*load jobs x 0 ≤ 13*load jobs y 0 := by
  let w := cell jobs y x
  let a := row w 0
  let b := row w 1
  let c := row w 2
  let X := col w 0
  let Y := col w 1
  let Z := col w 2
  have R (i : I) : load jobs y i = row w i := row_eq jobs y x i
  have C (i : I) : load jobs x i = col w i := col_eq jobs y x i
  have ab : b ≤ a := by simpa only [R] using ys.2
  have bc : c ≤ b := by simpa only [R] using ys.1
  have xy : Y ≤ X := by simpa only [C] using xs.2
  have yz : Z ≤ Y := by simpa only [C] using xs.1
  have conserved := (sum_load jobs x).trans (sum_load jobs y).symm
  change load jobs x 0 + (load jobs x 1 + (load jobs x 2 + 0)) =
    load jobs y 0 + (load jobs y 1 + (load jobs y 2 + 0)) at conserved
  have mass : X+Y+Z = a+b+c := by
    simpa only [C, R, Nat.add_zero, Nat.add_assoc] using conserved
  have en := opt y
  change load jobs x 0 * load jobs x 0 + (load jobs x 1 * load jobs x 1 +
    (load jobs x 2 * load jobs x 2 + 0)) ≤ load jobs y 0 * load jobs y 0 +
    (load jobs y 1 * load jobs y 1 + (load jobs y 2 * load jobs y 2 + 0)) at en
  have en' : X*X+Y*Y+Z*Z ≤ a*a+b*b+c*c := by
    simpa only [C, R, Nat.add_zero, Nat.add_assoc] using en
  rw [C, R]
  change 12*X ≤ 13*a
  by_cases result : 12*X ≤ 13*a
  · exact result
  exfalso
  have bad : 13*a < 12*X := by omega
  obtain ⟨budget,rise⟩ := geometry a b c X Y Z ab bc (by omega) mass en'
  have nonpeak (j : I) (nj : j ≠ 0) : c < col w j ∧ col w j < b := by
    rcases indices j with e|e|e
    · exact False.elim (nj e)
    · subst j; change c < Y ∧ Y < b; omega
    · subst j; change c < Z ∧ Z < b; omega
  have complement (i j : I) (hi : i ≠ 2) :
      w i j + w 2 j ≤ c ∨ row w i ≤ w i j + w 2 j :=
    row_move jobs y x K ok best i j hi true
  have jump (i j : I) (hi : i ≠ 2) :
      w i j = 0 ∨ row w i ≤ c + w i j := by
    have rr := row_move jobs y x K ok best i j hi false
    change w i j + c ≤ c ∨ row w i ≤ w i j + c at rr
    omega
  have full (j : I) (hj : j ≠ 0) : 0 < w 0 j ∧ 0 < w 1 j := by
    have bounds := nonpeak j hj
    have h0 := complement 0 j (by decide)
    have h1 := complement 1 j (by decide)
    change c < w 0 j + w 1 j + w 2 j ∧ w 0 j + w 1 j + w 2 j < b at bounds
    change w 0 j + w 2 j ≤ c ∨ a ≤ w 0 j + w 2 j at h0
    change w 1 j + w 2 j ≤ c ∨ b ≤ w 1 j + w 2 j at h1
    omega
  have third (i : I) (hi : i ≠ 2) : 3*w i 0 ≤ row w i := by
    have between : b ≤ row w i ∧ row w i ≤ a := by
      rcases indices i with e|e|e
      · subst i; change b ≤ a ∧ a ≤ a; omega
      · subst i; change b ≤ b ∧ b ≤ a; omega
      · exact False.elim (hi e)
    have positive (j : I) (ne : j ≠ 0) : 0 < w i j := by
      rcases indices i with e|e|e
      · subst i; exact (full j ne).1
      · subst i; exact (full j ne).2
      · exact False.elim (hi e)
    have floor (j : I) (ne : j ≠ 0) : row w i ≤ c + w i j := by
      have jj := jump i j hi
      have pos := positive j ne
      omega
    exact peak_third a b c X Y Z (row w i) (w i 0) (w i 1) (w i 2)
      between.2 between.1 rfl bad budget mass rise yz ab
      (floor 1 (by decide)) (floor 2 (by decide))
      (column_swap jobs y x opt i 1 (by decide)) (column_swap jobs y x opt i 2 (by decide))
  have top := third 0 (by decide)
  have next := third 1 (by decide)
  change 3*w 0 0 ≤ a at top
  change 3*w 1 0 ≤ b at next
  have peak : X = w 0 0 + w 1 0 + w 2 0 := rfl
  have light : w 2 0 ≤ c := by change w 2 0 ≤ w 2 0 + w 2 1 + w 2 2; omega
  have split := complement 0 0 (by decide)
  change w 0 0 + w 2 0 ≤ c ∨ a ≤ w 0 0 + w 2 0 at split
  have pos := jump 1 0 (by decide)
  change w 1 0 = 0 ∨ b ≤ c + w 1 0 at pos
  omega

end Three

/-- The selected global minimizer is arbitrary, even when energies tie.
The comparison schedule can be any schedule on the same three machines. -/
theorem m_eq_3_upper (jobs : List Nat) (x s : Schedule 3) (opt : QMin jobs x) :
    12*makespan jobs x ≤ 13*makespan jobs s := by
  let K := makespan jobs s
  obtain ⟨y, cap, best⟩ := cap_min_exists jobs K s (Nat.le_refl _)
  obtain ⟨y', ys, ey, my⟩ := Three.sort_schedule jobs y
  obtain ⟨x', xs, ex, mx⟩ := Three.sort_schedule jobs x
  have cap' : makespan jobs y' ≤ K := by rw [my]; exact cap
  have best' (t : Schedule 3) (h : makespan jobs t ≤ K) : energy jobs y' ≤ energy jobs t := by
    rw [ey]; exact best t h
  have opt' : QMin jobs x' := by intro t; rw [ex]; exact opt t
  have bound := Three.bound_sorted jobs y' x' K cap' best' opt' ys xs
  have peak : makespan jobs x' = load jobs x' 0 := by
    change max (load jobs x' 0) (max (load jobs x' 1) (max (load jobs x' 2) 0)) = _
    obtain ⟨hz,hy⟩ := xs
    omega
  have cap0 := Nat.le_trans (load_le_makespan jobs y' 0) cap'
  rw [← mx, peak]
  change load jobs y' 0 ≤ makespan jobs s at cap0
  omega

end L2

namespace L2.Box

private def moment (f : Int → Int) : List Int → Int
  | [] => 0
  | z::zs => f z + moment f zs
private abbrev s1 := moment (fun z => z)
private abbrev s2 := moment (fun z => z*z)

private theorem sq0 (z : Int) : 0 ≤ z*z := by
  have h := Int.sq_nonneg z
  rw [Int.pow_succ, Int.pow_one] at h
  exact h

private theorem center (zs : List Int) (n b : Int) :
    0 ≤ n*n*s2 zs - 2*n*b*s1 zs + (zs.length : Int)*b*b := by
  induction zs with
  | nil => simp [s1,s2,moment]
  | cons z zs ih =>
    have he : n*n*s2 (z::zs) - 2*n*b*s1 (z::zs) + ((z::zs).length : Int)*b*b =
        (n*z-b)*(n*z-b) + (n*n*s2 zs - 2*n*b*s1 zs + (zs.length : Int)*b*b) := by
      simp only [s1,s2,moment,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int]
      grind only
    rw [he]
    have h := sq0 (n*z-b)
    omega

private theorem cauchy (zs : List Int) (n : Int) (hn : 0 < n) (len : (zs.length : Int) = n) :
    s1 zs*s1 zs ≤ n*s2 zs := by
  by_cases ok : s1 zs*s1 zs ≤ n*s2 zs
  · exact ok
  · have h := center zs n (s1 zs)
    rw [len] at h
    have g := Int.mul_pos hn (show 0 < s1 zs*s1 zs-n*s2 zs by omega)
    have e : n*(s1 zs*s1 zs-n*s2 zs) = -(n*n*s2 zs-2*n*s1 zs*s1 zs+n*s1 zs*s1 zs) := by grind only
    omega

end L2.Box
namespace L2
namespace Higher

private theorem sf_swap (m n : Nat) (w : Fin m → Fin n → Nat) :
    sumF m (fun i => sumF n (w i)) = sumF n (fun j => sumF m (fun i => w i j)) := by
  induction m with
  | zero => simp [sumF, sumF_const]
  | succ m ih =>
    simp only [sumF] at *
    rw [ih (fun i => w i.succ), sumF_add]

private theorem sf_zero {n} (f : Fin n → Nat) (h : ∀ i, f i = 0) : sumF n f = 0 := by
  rw [sumF_congr h, sumF_const, Nat.mul_zero]

theorem sf_object {n} (f : Fin n → Nat) (i : Fin n) : f i ≤ sumF n f := by
  have h := sumF_mono n (f := fun k => if i = k then f i else 0) (g := f) (by
    intro j
    by_cases e : i = j
    · subst j
      simp
    · simp [e])
  simpa only [sumF_single] using h

private theorem sf_single_support {n} (f : Fin n → Nat) (i : Fin n)
    (total : f i = sumF n f) : ∀ j, j ≠ i → f j = 0 := by
  intro j nej
  by_cases z : f j = 0
  · exact z
  have h := sumF_mono n (f := fun k => (if i = k then f i else 0) +
      (if j = k then f j else 0)) (g := f) (by
    intro k
    by_cases a : i = k
    · subst k
      simp [nej]
    · by_cases b : j = k
      · subst k
        simp [a]
      · simp [a,b])
  simp only [sumF_add, sumF_single] at h
  omega

theorem sf_one {n} (f : Fin n → Nat) (i : Fin n)
    (off : ∀ j, j ≠ i → f j = 0) : sumF n f = f i := by
  calc
    _ = sumF n (fun k => if i = k then f i else 0) := sumF_congr (fun k => by
      by_cases h : i = k
      · subst k
        simp
      · simp [h, off k (Ne.symm h)])
    _ = f i := sumF_single ..

theorem sf_exists_pos {n} (f : Fin n → Nat) (h : 0 < sumF n f) :
    ∃ i, 0 < f i := by
  by_cases e : ∃ i, 0 < f i
  · exact e
  · have z := sf_zero f (fun i => by have : ¬ 0 < f i := fun h => e (Exists.intro i h); omega)
    omega

theorem min_index {n} (f : Fin n → Nat) (start : Fin n) :
    ∃ i, ∀ j, f i ≤ f j := by
  obtain ⟨i, _, h⟩ := objective_min_exists (fun _ : Fin n => True) f start trivial
  exact ⟨i, fun j => h j trivial⟩

theorem row_sum {m} (jobs : List Nat) (y x : Schedule m) (i : Fin m) :
    sumF m (cell jobs y x i) = load jobs y i := by
  induction jobs generalizing y x with
  | nil => simp [cell,load,sumF_const]
  | cons p ps ih =>
    change sumF m (fun j => (if y 0 = i then (if x 0 = j then p else 0) else 0) +
      cell ps (fun n => y (n+1)) (fun n => x (n+1)) i j) = _
    rw [sumF_add, ih]
    by_cases h : y 0 = i <;> simp [load,h,sumF_single,sumF_const]

theorem col_sum {m} (jobs : List Nat) (y x : Schedule m) (j : Fin m) :
    sumF m (fun i => cell jobs y x i j) = load jobs x j := by
  induction jobs generalizing y x with
  | nil => simp [cell,load,sumF_const]
  | cons p ps ih =>
    change sumF m (fun i => (if y 0 = i then (if x 0 = j then p else 0) else 0) +
      cell ps (fun n => y (n+1)) (fun n => x (n+1)) i j) = _
    rw [sumF_add, ih, sumF_single] <;> rfl

theorem weight_rest {m} (jobs : List Nat) (y x : Schedule m) (i j : Fin m) :
    weight jobs (fun n => decide (y n = i ∧ x n ≠ j)) + cell jobs y x i j = load jobs y i := by
  induction jobs generalizing y x with
  | nil => rfl
  | cons p ps ih =>
    have h := ih (fun n => y (n+1)) (fun n => x (n+1))
    by_cases e : y 0 = i <;> by_cases k : x 0 = j <;>
      simp [weight,cell,load,e,k] at * <;> omega

theorem transpose_cell {m} (jobs : List Nat) (y x : Schedule m) (i j : Fin m) :
    cell jobs x y j i = cell jobs y x i j := by
  induction jobs generalizing y x with
  | nil => rfl
  | cons p ps ih =>
    by_cases a : y 0 = i <;> by_cases b : x 0 = j <;> simp [cell,a,b,ih]

/-- A pointwise comparison strict in one coordinate is strict on the sum. -/
theorem sf_lt_of_lt_at {n} (f g : Fin n → Nat) (i : Fin n)
    (le : ∀ j, f j ≤ g j) (lt : f i < g i) : sumF n f < sumF n g := by
  have h := sumF_mono n (f := fun j => f j + (if i = j then 1 else 0)) (g := g) (by
    intro j
    by_cases e : i = j
    · subst j
      simp only [ite_true]
      omega
    · simpa [e] using le j)
  simp only [sumF_add, sumF_single] at h
  omega

end Higher
end L2
namespace L2.Higher

/-- A two-schedule intersection table with all transferable cells and column complements. -/
structure Operational {m : Nat} (c r : Fin m → Nat) where
  w : Fin m → Fin m → Nat
  row : ∀ i, sumF m (w i) = r i
  col : ∀ j, sumF m (fun i => w i j) = c j
  part : ∀ i j a, 0 < w i j → r i ≤ r a + w i j
  rest : ∀ i j b, w i j < c j → w i j ≤ c b

  rowRest : ∀ i j a, w i j < r i → w i j ≤ r a
  colPart : ∀ i j b, 0 < w i j → c j ≤ c b + w i j
  lock : ∀ i a j, i ≠ a → w i j + w a j ≤ r a ∨ r i ≤ w i j + w a j

/-- Pool the selected column's bundles from two rows on the second row. -/
def pool {m} (y x : Schedule m) (i a j : Fin m) : Schedule m :=
  fun k => if y k = i ∨ y k = a then (if x k = j then a else i) else y k

theorem pool_target {m} (ps : List Nat) (y x : Schedule m) (i a j : Fin m)
    (ne : i ≠ a) :
    load ps (pool y x i a j) a = cell ps y x i j + cell ps y x a j := by
  induction ps generalizing y x with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun n => y (n+1)) (fun n => x (n+1))
    change (if pool y x i a j 0 = a then p else 0) +
      load ps (pool (fun n => y (n+1)) (fun n => x (n+1)) i a j) a = _
    rw [tail]
    by_cases h : y 0 = i <;> by_cases k : y 0 = a <;> by_cases v : x 0 = j <;>
      simp_all [pool,cell,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem pool_other {m} (ps : List Nat) (y x : Schedule m) (i a j k : Fin m)
    (hi : i ≠ k) (ha : a ≠ k) :
    load ps (pool y x i a j) k = load ps y k := by
  induction ps generalizing y x with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun n => y (n+1)) (fun n => x (n+1))
    change (if pool y x i a j 0 = k then p else 0) +
      load ps (pool (fun n => y (n+1)) (fun n => x (n+1)) i a j) k = _
    rw [tail]
    by_cases h : y 0 = i <;> by_cases g : y 0 = a <;> by_cases v : x 0 = j <;>
      simp_all [pool,load]

theorem lock_rows {m} (ps : List Nat) (y x : Schedule m) (cap : Nat)
    (ok : makespan ps y ≤ cap)
    (best : ∀ t : Schedule m, makespan ps t ≤ cap → energy ps y ≤ energy ps t)
    (i a j : Fin m) (ne : i ≠ a) :
    cell ps y x i j + cell ps y x a j ≤ load ps y a ∨
    load ps y i ≤ cell ps y x i j + cell ps y x a j := by
  let t := pool y x i a j
  have dst := pool_target ps y x i a j ne
  change load ps t a = _ at dst
  have other := fun k (hi : i ≠ k) (ha : a ≠ k) => pool_other ps y x i a j k hi ha
  have mass := sumF_replace_two (load ps y) (load ps t) i a ne
    (fun k hi ha => (other k hi ha).symm)
  rw [sum_load,sum_load] at mass
  by_cases h : load ps t a ≤ load ps y a
  · exact Or.inl (by omega)
  · right
    let d := load ps t a - load ps y a
    have H := capped_change_bound ps y t cap ok best i a d ne (by dsimp [d] <;> omega)
      (by dsimp [d] <;> omega) (by dsimp [d] <;> omega) other
    dsimp [d] at H
    omega

end L2.Higher

namespace L2.W4

open Higher

theorem sum_ofFn (n : Nat) (f : Fin n → Nat) :
    (List.ofFn f).sum = sumF n f := by
  induction n with
  | zero => simp [sumF]
  | succ n ih => simp only [List.ofFn_succ,List.sum_cons,sumF,ih]

structure Chart (m : Nat) (v : Fin m → Nat) where
  ix : Fin m → Fin m
  onto : ∀ i, ∃ j, ix j = i
  inj : ∀ i j, ix i = ix j → i = j
  ordered : ∀ i j, i.val ≤ j.val → v (ix i) ≤ v (ix j)
  total : ∀ f : Fin m → Nat, sumF m (fun i => f (ix i)) = sumF m f

theorem chart_exists {m} (v : Fin m → Nat) : Nonempty (Chart m v) := by
  let le := fun i j : Fin m => decide (v i ≤ v j)
  let xs := (List.finRange m).mergeSort le
  have P : xs.Perm (List.finRange m) := List.mergeSort_perm ..
  have len : xs.length = m := P.length_eq.trans List.length_finRange
  let ix := fun i : Fin m => xs[i.val]'(by rw [len]; exact i.isLt)
  have ofn : List.ofFn ix = xs := by
    apply List.ext_getElem
    · simp [len]
    · intro i h k
      simp [ix,List.getElem_ofFn]
  have ord : xs.Pairwise (fun i j => le i j = true) := List.pairwise_mergeSort
    (by intro a b c h k; simp [le] at * <;> omega)
    (by intro a b; simp [le] <;> omega) _
  have nod := P.symm.nodup (List.nodup_finRange m)
  have apart (i j : Fin m) (h : i.val < j.val) : ix i ≠ ix j :=
    List.pairwise_iff_getElem.mp nod i.val j.val (by omega) (by omega) h
  refine ⟨⟨ix,?_,?_,?_,?_⟩⟩
  · intro i
    have mem := P.mem_iff.mpr (List.mem_finRange i)
    obtain ⟨j,h,e⟩ := List.getElem_of_mem mem
    exact ⟨⟨j,by omega⟩,e⟩
  · intro i j e
    by_cases h : i.val < j.val
    · exact False.elim (apart i j h e)
    · by_cases k : j.val < i.val
      · exact False.elim (apart j i k e.symm)
      · exact Fin.ext (by omega)
  · intro i j ij
    by_cases h : i.val < j.val
    · exact of_decide_eq_true (List.pairwise_iff_getElem.mp ord i.val j.val
        (by omega) (by omega) h)
    · have e : i = j := Fin.ext (by omega)
      subst j
      exact Nat.le_refl _
  · intro f
    have h := (P.map f).sum_nat
    rw [← ofn] at h
    simpa only [List.finRange,List.map_ofFn,Function.comp_def,sum_ofFn] using h

def reorder {m} {x y : Fin m → Nat} (A : Chart m y) (B : Chart m x)
    (t : Operational x y) :
    Operational (fun j => x (B.ix j)) (fun i => y (A.ix i)) where
  w i j := t.w (A.ix i) (B.ix j)
  row i := (B.total (t.w (A.ix i))).trans (t.row (A.ix i))
  col j := (A.total (fun i => t.w i (B.ix j))).trans (t.col (B.ix j))
  part i j k := t.part _ _ _
  rest i j k := t.rest _ _ _
  rowRest i j k := t.rowRest _ _ _
  colPart i j k := t.colPart _ _ _
  lock i a j h := t.lock _ _ _ (fun e => h (A.inj i a e))

/-- Count positive heavy-row intersections from both sides of the same table. -/
theorem interleaving_impossible {m : Nat} {x y : Fin m → Nat}
    (t : Operational x y) (light peak : Fin m) (u : Nat)
    (hi : ∀ i, y i ≤ u) (big : u < x peak)
    (sparse : ∀ i, i ≠ light → 3*y light < 2*y i)
    (middle : ∀ i j, i ≠ light → j ≠ peak → x j < y i)
    (above : ∀ j, j ≠ peak → y light < x j) : False := by
  let mark := fun (i j : Fin m) => if i ≠ light ∧ 0 < t.w i j then 1 else 0
  let rows := fun i => sumF m (mark i)
  let cols := fun j => sumF m (fun i => mark i j)
  have rowBound (i : Fin m) : rows i + (if light=i then 2 else 0) ≤ 2 := by
    by_cases e : light=i
    · subst i; simp [rows,mark,sumF_const]
    · have s := sparse i (Ne.symm e)
      let d := y i - y light
      have hw := sumF_mono m (f := fun j => d*mark i j) (g := t.w i) (by
        intro j; by_cases h : 0 < t.w i j
        · have g := t.part i j light h
          simp [mark,Ne.symm e,h,d] <;> omega
        · simp [mark,h])
      rw [sumF_scale,t.row] at hw
      change d*rows i ≤ y i at hw
      simp only [if_neg e,Nat.add_zero]
      by_cases good : rows i ≤ 2
      · exact good
      · have too := Nat.mul_le_mul_left d (show 3 ≤ rows i by omega)
        dsimp [d] at too hw
        omega
  have rowTop := sumF_mono m rowBound
  simp only [sumF_const,sumF_add,sumF_single] at rowTop
  have pos (j : Fin m) (h : y light < x j) : ∃ i, i ≠ light ∧ 0 < t.w i j := by
    by_cases existsI : ∃ i, i ≠ light ∧ 0 < t.w i j
    · exact existsI
    · exfalso
      have single := sf_one (fun i => t.w i j) light (by
        intro i ni; have g : ¬ 0 < t.w i j := fun z => existsI ⟨i,ni,z⟩ <;> omega)
      have bound := sf_object (t.w light) j
      rw [t.row] at bound
      rw [t.col] at single
      omega
  have colBound (j : Fin m) : 2 ≤ cols j + (if peak=j then 1 else 0) := by
    have increase : y light < x j := by
      by_cases e : j=peak
      · subst j; exact Nat.lt_of_le_of_lt (hi light) big
      · exact above j e
    obtain ⟨i,ni,pi⟩ := pos j increase
    by_cases e : peak=j
    · have h := sf_object (fun k => mark k j) i
      change mark i j ≤ cols j at h
      simp [mark,ni,pi] at h
      simp [e] <;> omega
    · obtain ⟨k,ki,nk,pk⟩ : ∃ k, k ≠ i ∧ k ≠ light ∧ 0 < t.w k j := by
        by_cases more : ∃ k, k ≠ i ∧ k ≠ light ∧ 0 < t.w k j
        · exact more
        · exfalso
          have part (k : Fin m) : t.w k j =
              (if i=k then t.w i j else 0) + (if light=k then t.w light j else 0) := by
            by_cases a : i=k
            · subst k; simp [Ne.symm ni]
            · by_cases b : light=k
              · subst k; simp [ni]
              · have z : ¬0<t.w k j := fun h => more ⟨k,Ne.symm a,Ne.symm b,h⟩
                simp [a,b] <;> omega
          have sum := sumF_congr part
          rw [t.col,sumF_add,sumF_single,sumF_single] at sum
          have mid := middle i j ni (Ne.symm e)
          rcases t.lock i light j ni with l|l <;> omega
      have two := sumF_mono m (f := fun l => (if i=l then 1 else 0)+(if k=l then 1 else 0))
        (g := fun l => mark l j) (by
          intro l
          by_cases h : i=l
          · subst l; simp [mark,ni,pi,ki]
          · by_cases g : k=l
            · subst l; simp [mark,nk,pk,Ne.symm ki]
            · simp [h,g])
      simp only [sumF_add,sumF_single] at two
      simpa [e,cols] using two
  have colBottom := sumF_mono m colBound
  simp only [sumF_const,sumF_add,sumF_single] at colBottom
  have equal : sumF m rows = sumF m cols := Higher.sf_swap m m mark
  omega

end L2.W4

namespace L2.W4

/-- Supporting plane of the conditional energy at the proposed peak and a
    matched capped load. The gradient in the second coordinate has the sign
    required by the direction in which that coordinate was displaced. -/
theorem remove_one (n H X z t S E : Int) (hn : 0 < n) (large : H < X)
    (budget : n*X*X+n*t*t+(S-X-t)*(S-X-t) ≤ n*E)
    (box : 0 ≤ n*H*H+(S-z-H)*(S-z-H)-n*(E-z*z))
    (sx : 0 ≤ (n+1)*H+z-S)
    (st : (t ≤ z ∧ (n+1)*z+H ≤ S) ∨ (z ≤ t ∧ S ≤ (n+1)*z+H)) : False := by
  have p := Int.mul_nonneg sx (show 0 ≤ X-H by omega)
  have q : 0 ≤ ((n+1)*z+H-S)*(t-z) := by
    rcases st with ⟨a,b⟩|⟨a,b⟩
    · have h := Int.mul_nonneg (show 0 ≤ S-((n+1)*z+H) by omega)
        (show 0 ≤ z-t by omega)
      grind only
    · exact Int.mul_nonneg (by omega) (by omega)
  have xx := Int.mul_pos hn (Int.mul_pos (show 0 < X-H by omega) (by omega : 0 < X-H))
  have tt := Int.mul_nonneg (Int.le_of_lt hn) (Box.sq0 (t-z))
  have l := Box.sq0 ((X-H)+(t-z))
  have e : (n*X*X+n*t*t+(S-X-t)*(S-X-t)-n*E) -
       (n*H*H+(S-z-H)*(S-z-H)-n*(E-z*z)) =
       2*(((n+1)*H+z-S)*(X-H)) + 2*(((n+1)*z+H-S)*(t-z)) +
       n*((X-H)*(X-H)) + n*((t-z)*(t-z)) + ((X-H)+(t-z))*((X-H)+(t-z)) := by
    grind only
  omega

/-- The unconstrained peak parabola increases above the comparison cap. -/
theorem peak_contradiction (n H X S E : Int) (hn : 0 < n) (large : H < X)
    (massBound : S ≤ (n+1)*H)
    (en : n*X*X+(S-X)*(S-X) ≤ n*E)
    (cert : 0 ≤ n*H*H+(S-H)*(S-H)-n*E) : False := by
  have pos := Int.mul_pos (show 0 < X-H by omega) (show 0 < X-H by omega)
  have d := Int.mul_pos (show 0 < n+1 by omega) pos
  have g := Int.mul_nonneg (show 0 ≤ (n+1)*H-S by omega) (show 0 ≤ X-H by omega)
  have e : (n*X*X+(S-X)*(S-X))-(n*H*H+(S-H)*(S-H)) =
      (n+1)*((X-H)*(X-H))+2*(((n+1)*H-S)*(X-H)) := by grind only
  omega

end L2.W4

namespace L2
structure JobFraction where
  num : Nat
  den : Nat
  pos : 0 < den

/-- p / D and f.num / f.den are equal by cross multiplication at each index. -/
inductive Represents : List JobFraction → List Nat → Nat → Prop where
  | nil (D : Nat) : Represents [] [] D
  | cons {xs ns D} (f : JobFraction) (p : Nat)
      (equal : p*f.den = f.num*D) (tail : Represents xs ns D) :
      Represents (f::xs) (p::ns) D

theorem Represents.scale {xs ns D} (h : Represents xs ns D) (k : Nat) :
    Represents xs (ns.map (fun p => k*p)) (k*D) := by
  induction h with
  | nil D => exact .nil _
  | cons f p eq _ ih =>
    apply Represents.cons f (k*p)
    · rw [Nat.mul_assoc, eq, Nat.mul_left_comm k]
    · exact ih

def clearDenominators : List JobFraction → RationalJobs
  | [] => ⟨[], 1, by decide⟩
  | f :: fs =>
    let t := clearDenominators fs
    ⟨(f.num*t.denominator) :: t.numerators.map (fun p => f.den*p),
      f.den*t.denominator, Nat.mul_pos f.pos t.positive⟩

theorem clearDenominators_correct (jobs : List JobFraction) :
    Represents jobs (clearDenominators jobs).numerators (clearDenominators jobs).denominator := by
  induction jobs with
  | nil => exact .nil _
  | cons f fs ih =>
    change Represents (f::fs) ((f.num*(clearDenominators fs).denominator) ::
      (clearDenominators fs).numerators.map (fun p => f.den*p))
      (f.den*(clearDenominators fs).denominator)
    apply Represents.cons f (f.num*(clearDenominators fs).denominator)
    · simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    · exact ih.scale f.den

def rationalLoad {m : Nat} (jobs : List JobFraction) (s : Schedule m) (i : Fin m) : JobFraction :=
  let v := clearDenominators jobs
  ⟨load v.numerators s i, v.denominator, v.positive⟩

def rationalMakespan {m : Nat} (jobs : List JobFraction) (s : Schedule m) : JobFraction :=
  let v := clearDenominators jobs
  ⟨makespan v.numerators s, v.denominator, v.positive⟩

def rationalEnergy {m : Nat} (jobs : List JobFraction) (s : Schedule m) : JobFraction :=
  let v := clearDenominators jobs
  ⟨energy v.numerators s, v.denominator*v.denominator, Nat.mul_pos v.positive v.positive⟩

def within (A B : Nat) (v w : JobFraction) : Prop := (A*v.num)*w.den ≤ (B*w.num)*v.den

def rationalQMin {m : Nat} (jobs : List JobFraction) (x : Schedule m) : Prop :=
  ∀ s : Schedule m, within 1 1 (rationalEnergy jobs x) (rationalEnergy jobs s)

theorem rationalQMin_iff {m : Nat} (jobs : List JobFraction) (s : Schedule m) :
    rationalQMin jobs s ↔ QMin (clearDenominators jobs).numerators s := by
  unfold rationalQMin QMin
  simp only [within, rationalEnergy, Nat.one_mul,
    Nat.mul_le_mul_right_iff (Nat.mul_pos (clearDenominators jobs).positive (clearDenominators jobs).positive)]

theorem rational_makespan_iff {m : Nat} (jobs : List JobFraction)
    (x s : Schedule m) (A B : Nat) :
    within A B (rationalMakespan jobs x) (rationalMakespan jobs s) ↔
      A*makespan (clearDenominators jobs).numerators x ≤
      B*makespan (clearDenominators jobs).numerators s :=
  Nat.mul_le_mul_right_iff (clearDenominators jobs).positive


end L2

namespace L2.W5
def nn : List Int → Prop
  | [] => True
  | z::zs => 0 ≤ z ∧ nn zs

def dot (a : Int) : List Int → List Int → Int
  | c::cs,b::bs => c*(a*b) + dot a cs bs
  | _,_ => 0

def rowOK (a : Int) : List Int → List Int → Prop
  | c::cs,b::bs => (0 ≤ c ∨ a=0 ∨ b=0) ∧ rowOK a cs bs
  | _,_ => True

def gram (z : List Int) : List (List Int) → List Int → Int
  | c::cs,a::as_ => dot a c z + gram z cs as_
  | _,_ => 0

def gramOK (z : List Int) : List (List Int) → List Int → Prop
  | c::cs,a::as_ => rowOK a c z ∧ gramOK z cs as_
  | _,_ => True

theorem dot_pos (a : Int) (ha : 0 ≤ a) (cs bs : List Int) (hb : nn bs)
    (ok : rowOK a cs bs) : 0 ≤ dot a cs bs := by
  induction cs generalizing bs with
  | nil => cases bs <;> exact Int.le_refl 0
  | cons c cs ih =>
    cases bs with
    | nil => exact Int.le_refl 0
    | cons b bs =>
      obtain ⟨cb,tail⟩ := ok
      obtain ⟨pb,rest⟩ := hb
      have one : 0 ≤ c*(a*b) := by
        rcases cb with pos|e|e
        · exact Int.mul_nonneg pos (Int.mul_nonneg ha pb)
        · simp [e]
        · simp [e]
      exact Int.add_nonneg one (ih bs rest tail)

theorem gram_pos (z : List Int) (hz : nn z) (M : List (List Int))
    (xs : List Int) (hx : nn xs) (ok : gramOK z M xs) : 0 ≤ gram z M xs := by
  induction M generalizing xs with
  | nil => cases xs <;> exact Int.le_refl 0
  | cons c cs ih =>
    cases xs with
    | nil => exact Int.le_refl 0
    | cons a xs =>
      obtain ⟨ha,ht⟩ := hx
      obtain ⟨row,tail⟩ := ok
      exact Int.add_nonneg (dot_pos a ha c z hz row) (ih xs ht tail)

theorem gram_rule {P : Int} (d : Int) (z : List Int) (M : List (List Int))
    (pos : 0 < d) (hz : nn z) (ok : gramOK z M z) (id : d*P = gram z M z) :
    0 ≤ P := by
  by_cases h : 0 ≤ P
  · exact h
  · have g := gram_pos z hz M z hz ok
    have neg := Int.mul_neg_of_pos_of_neg pos (show P<0 by omega)
    omega

macro "cone_certificate " d:num z:term:arg mat:term:arg : tactic =>
  `(tactic|
    (apply gram_rule ($d : Int) $z $mat
     · decide
     · simp only [nn, and_true]; repeat (first | constructor | assumption | omega)
     · simp only [gramOK, rowOK, and_true]; repeat (first | constructor | exact Or.inl (by decide) | omega)
     · simp only [gram, dot]; grind only))


end L2.W5

namespace L2.W5
open Higher
theorem locked {m : Nat} (jobs : List Nat) (s t : Schedule m) (K : Nat)
    (under : makespan jobs s ≤ K)
    (best : makespan jobs t ≤ K → energy jobs s ≤ energy jobs t)
    (i j : Fin m) (ne : i ≠ j)
    (other : ∀ k, i ≠ k → j ≠ k → load jobs t k = load jobs s k) :
    load jobs t j ≤ load jobs s j ∨ load jobs s i ≤ load jobs t j := by
  by_cases lo : load jobs t j ≤ load jobs s j
  · exact Or.inl lo
  right
  by_cases hi : load jobs s i ≤ load jobs t j
  · exact hi
  exfalso
  have conserved := sumF_replace_two (load jobs s) (load jobs t) i j ne
    (fun k a b => (other k a b).symm)
  rw [sum_load, sum_load] at conserved
  have cap (k : Fin m) : load jobs s k ≤ K :=
    Nat.le_trans (load_le_makespan jobs s k) under
  have ok : makespan jobs t ≤ K := by
    apply maxF_le
    intro k
    by_cases ei : i = k
    · subst k; have := cap i; omega
    · by_cases ej : j = k
      · subst k; have := cap i; omega
      · rw [other k ei ej]; exact cap k
  have q := best ok
  have sq := sumF_replace_two (fun k => load jobs s k * load jobs s k)
    (fun k => load jobs t k * load jobs t k) i j ne
    (fun k a b => by rw [other k a b])
  change energy jobs t + _ + _ = energy jobs s + _ + _ at sq
  have two := two_comparison (load jobs s i) (load jobs s j)
    (load jobs t i) (load jobs t j) (by omega) (by omega)
  omega


/-- Keep the chosen cells (or the complement of the second cell) together on l. -/
def groupOn {m} (y x : Schedule m) (i k j l : Fin m) (keep : Bool) : Schedule m :=
  fun n => if x n = j then (if y n = i then l else j)
    else if x n = l then (if decide (y n = k) = keep then l else j) else x n

theorem group_mass {m} (ps : List Nat) (y x : Schedule m) (i k j l : Fin m)
    (ne : j ≠ l) (keep : Bool) :
    load ps (groupOn y x i k j l keep) l = cell ps y x i j +
      weight ps (fun n => decide (x n = l ∧ decide (y n = k) = keep)) := by
  induction ps generalizing y x with
  | nil => rfl
  | cons p ps ih =>
    change (if groupOn y x i k j l keep 0 = l then p else 0) +
      load ps (groupOn (fun n => y (n+1)) (fun n => x (n+1)) i k j l keep) l = _
    rw [ih]
    by_cases h : x 0 = j <;> by_cases b : x 0 = l <;>
      by_cases a : y 0 = i <;> by_cases c : y 0 = k <;> cases keep <;>
      simp_all [groupOn,cell,weight,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem group_outside {m} (ps : List Nat) (y x : Schedule m) (i k j l v : Fin m)
    (hj : j ≠ v) (hl : l ≠ v) (keep : Bool) :
    load ps (groupOn y x i k j l keep) v = load ps x v := by
  induction ps generalizing y x with
  | nil => rfl
  | cons p ps ih =>
    change (if groupOn y x i k j l keep 0 = v then p else 0) +
      load ps (groupOn (fun n => y (n+1)) (fun n => x (n+1)) i k j l keep) v = _
    rw [ih]
    by_cases a : x 0 = j <;> by_cases b : x 0 = l <;> by_cases c : y 0 = i <;>
      by_cases d : y 0 = k <;> cases keep <;> simp_all [load,groupOn]

structure BundleTable {m : Nat} (x y : Fin m → Nat) extends Higher.Operational x y where
  swap : ∀ i k j l, j ≠ l → w i j ≤ w k l ∨ x j + w k l ≤ x l + w i j
  join : ∀ i k j l, j ≠ l → w i j + w k l ≤ x l ∨ x j ≤ w i j + w k l

def scheduleTable {m} (jobs : List Nat) (x y : Schedule m) (cap : Nat)
    (global : QMin jobs x) (ok : makespan jobs y ≤ cap)
    (best : ∀ t : Schedule m, makespan jobs t ≤ cap → energy jobs y ≤ energy jobs t) :
    BundleTable (load jobs x) (load jobs y) := by
  let w := cell jobs y x
  let c := load jobs x
  let r := load jobs y
  let act : Higher.Operational c r := by
    refine ⟨w,Higher.row_sum jobs y x,Higher.col_sum jobs y x,?_,?_,?_,?_,?_⟩
    · intro i j a pos
      have h := capped_transfer jobs y cap ok best i a
        (fun n => decide (y n = i ∧ x n = j))
        (fun n hn => (of_decide_eq_true hn).1) (by rwa [weight_cell])
      rwa [weight_cell] at h
    · intro i j b proper
      have bal := weight_rest jobs x y j i
      rw [transpose_cell] at bal
      change _ + w i j = c j at bal
      have h := global_transfer jobs x global j b (fun n => decide (x n = j ∧ y n ≠ i))
        (fun n hn => (of_decide_eq_true hn).1) (by omega)
      change c j ≤ c b + _ at h
      omega
    · intro i j a proper
      have bal := weight_rest jobs y x i j
      change _ + w i j = r i at bal
      have h := capped_transfer jobs y cap ok best i a (fun n => decide (y n = i ∧ x n ≠ j))
        (fun n hn => (of_decide_eq_true hn).1) (by omega)
      change r i ≤ r a + _ at h
      omega
    · intro i j b pos
      have P : 0 < cell jobs x y j i := by rw [transpose_cell]; exact pos
      have h := global_transfer jobs x global j b (fun n => decide (x n = j ∧ y n = i))
        (fun n hn => (of_decide_eq_true hn).1) (by rwa [weight_cell])
      rw [weight_cell,transpose_cell] at h
      exact h
    · exact lock_rows jobs y x cap ok best

  -- Construct the table directly so the inherited weights reduce to the original cells.
  change BundleTable c r
  let actual : Higher.Operational c r := act
  have getWeight (i j) : actual.w i j = w i j := by rfl
  refine { toOperational := actual, swap := ?_, join := ?_ }
  · intro i k j l ne
    simp only [getWeight]
    let t := groupOn y x i k j l false
    have H := locked jobs x t (makespan jobs x) (Nat.le_refl _) (fun _ => global t)
      j l ne (fun v hj hl => group_outside jobs y x i k j l v hj hl false)
    have G := group_mass jobs y x i k j l ne false
    have B := Higher.weight_rest jobs x y l k
    rw [Higher.transpose_cell jobs y x k l] at B
    simp only [decide_eq_false_iff_not] at G
    change load jobs t l = w i j + weight jobs (fun n => decide (x n = l ∧ y n ≠ k)) at G
    change _ + w k l = c l at B
    change load jobs t l ≤ c l ∨ c j ≤ load jobs t l at H
    omega
  · intro i k j l ne
    simp only [getWeight]
    let t := groupOn y x i k j l true
    have H := locked jobs x t (makespan jobs x) (Nat.le_refl _) (fun _ => global t)
      j l ne (fun v hj hl => group_outside jobs y x i k j l v hj hl true)
    have G := group_mass jobs y x i k j l ne true
    simp only [decide_eq_true_eq] at G
    rw [weight_cell,Higher.transpose_cell jobs y x k l] at G
    change load jobs t l = w i j + w k l at G
    change load jobs t l ≤ c l ∨ c j ≤ load jobs t l at H
    omega

def sortedTable {m} {x y : Fin m → Nat} (A : W4.Chart m y) (B : W4.Chart m x)
    (t : BundleTable x y) : BundleTable (fun j => x (B.ix j)) (fun i => y (A.ix i)) where
  toOperational := W4.reorder A B t.toOperational
  swap i k j l ne := t.swap _ _ _ _ (fun h => ne (B.inj _ _ h))
  join i k j l ne := t.join _ _ _ _ (fun h => ne (B.inj _ _ h))
end L2.W5

namespace L2.W5

/-- Labels for the machines left after deleting a specified machine. -/
structure Remaining (n : Nat) (drop : Fin (n+1)) where
  put : Fin n → Fin (n+1)
  get : Fin (n+1) → Fin n
  off : ∀ i, put i ≠ drop
  leftInv : ∀ i, get (put i) = i
  rightInv : ∀ i, i ≠ drop → put (get i) = i

def remaining {n : Nat} (hn : 0 < n) (drop : Fin (n+1)) : Remaining n drop := by
  let put (i : Fin n) : Fin (n+1) :=
    ⟨if i.val < drop.val then i.val else i.val+1, by have := i.isLt; split <;> omega⟩
  let get (j : Fin (n+1)) : Fin n :=
    ⟨if j.val < drop.val then j.val else if drop.val < j.val then j.val-1 else 0,
      by have := j.isLt; have := drop.isLt; split <;> first | omega | split <;> omega⟩
  refine ⟨put,get,?_,?_,?_⟩
  · intro i e
    have eq := congrArg Fin.val e
    change (if i.val < drop.val then i.val else i.val+1) = drop.val at eq
    split at eq <;> omega
  · intro i
    apply Fin.ext
    by_cases h : i.val < drop.val
    · simp [put,get,h]
    · have h1 : drop.val < i.val+1 := by omega
      have h2 : ¬ i.val+1 < drop.val := by omega
      simp [put,get,h,h1,h2]
  · intro j ne
    have neq : j.val ≠ drop.val := fun e => ne (Fin.ext e)
    apply Fin.ext
    by_cases h : j.val < drop.val
    · simp [put,get,h]
    · have g : drop.val < j.val := by omega
      have g1 : ¬ j.val-1 < drop.val := by omega
      simp [put,get,h,g,g1] <;> omega

theorem split_sum {n d} (R : Remaining n d) (f : Fin (n+1) → Nat) :
    sumF (n+1) f = f d + sumF n (fun i => f (R.put i)) := by
  let hit (j : Fin (n+1)) (i : Fin n) := if R.put i = j then f (R.put i) else 0
  have line (j : Fin (n+1)) : f j = (if d=j then f d else 0) + sumF n (hit j) := by
    by_cases h : j=d
    · subst j
      have zero := Higher.sf_zero (hit d) (fun i => by simp [hit,R.off i])
      simp [zero]
    · have pick := R.rightInv j h
      have only : ∀ i, i ≠ R.get j → hit j i = 0 := by
        intro i diff
        have miss : R.put i ≠ j := by
          intro e
          exact diff ((R.leftInv i).symm.trans (congrArg R.get e))
        simp [hit,miss]
      rw [Higher.sf_one (hit j) (R.get j) only]
      simp [hit,pick,Ne.symm h]
  rw [sumF_congr line,sumF_add,sumF_single,Higher.sf_swap (n+1) n hit]
  have column (i : Fin n) : sumF (n+1) (fun j => hit j i) = f (R.put i) :=
    sumF_single (n+1) (R.put i) (f (R.put i))
  rw [sumF_congr column]

/-- Mask by zeroing instead of shortening the list. All original job indices survive. -/
def mask {m} : List Nat → Schedule m → Fin m → List Nat
  | [], _, _ => []
  | p::ps, x, d => (if x 0 = d then 0 else p) :: mask ps (fun k => x (k+1)) d

theorem mask_balance {m} (ps : List Nat) (x y : Schedule m) (d i : Fin m) :
    load (mask ps x d) y i + cell ps y x i d = load ps y i := by
  induction ps generalizing x y with
  | nil => rfl
  | cons p ps ih =>
    have h := ih (fun k => x (k+1)) (fun k => y (k+1))
    by_cases g : y 0 = i <;> by_cases b : x 0 = d <;>
      simp only [mask,load,cell,g,b,if_true,if_false] at * <;> omega

def liftAssignment {n d} (R : Remaining n d) (x : Schedule (n+1))
    (s : Schedule n) : Schedule (n+1) := fun j => if x j=d then d else R.put (s j)

theorem load_dropped {n d} (R : Remaining n d) (ps : List Nat)
    (x : Schedule (n+1)) (s : Schedule n) :
    load ps (liftAssignment R x s) d = load ps x d := by
  induction ps generalizing x s with
  | nil => rfl
  | cons p ps ih =>
    change (if liftAssignment R x s 0=d then p else 0) +
      load ps (liftAssignment R (fun k => x (k+1)) (fun k => s (k+1))) d = _
    rw [ih]
    by_cases h : x 0=d <;> simp [liftAssignment,load,h,R.off]

theorem load_kept {n d} (R : Remaining n d) (ps : List Nat)
    (x : Schedule (n+1)) (s : Schedule n) (i : Fin n) :
    load ps (liftAssignment R x s) (R.put i) = load (mask ps x d) s i := by
  induction ps generalizing x s with
  | nil => rfl
  | cons p ps ih =>
    change (if liftAssignment R x s 0=R.put i then p else 0) +
      load ps (liftAssignment R (fun k => x (k+1)) (fun k => s (k+1))) (R.put i) = _
    rw [ih]
    have inj : R.put (s 0) = R.put i ↔ s 0=i := by
      constructor
      · intro e; simpa only [R.leftInv] using congrArg R.get e
      · exact congrArg R.put
    by_cases hx : x 0=d <;> simp [liftAssignment,mask,load,hx,Ne.symm (R.off i),inj]

theorem lift_energy {n d} (R : Remaining n d) (ps : List Nat)
    (x : Schedule (n+1)) (s : Schedule n) :
    energy ps (liftAssignment R x s) = load ps x d*load ps x d + energy (mask ps x d) s := by
  unfold energy
  rw [split_sum R,load_dropped]
  simp only [load_kept]

def merge {n d} (R : Remaining n d) (ell : Fin (n+1)) (y : Schedule (n+1)) :
    Schedule n := fun j => if y j=d then R.get ell else R.get (y j)

theorem merge_load {n d} (R : Remaining n d) (ps : List Nat) (y : Schedule (n+1))
    (ell : Fin (n+1)) (i : Fin n) :
    load ps (merge R ell y) i =
      load ps y (R.put i) + (if R.get ell=i then load ps y d else 0) := by
  induction ps generalizing y with
  | nil => simp [load]
  | cons p ps ih =>
    change (if merge R ell y 0=i then p else 0) +
      load ps (merge R ell (fun k => y (k+1))) i = _
    rw [ih]
    by_cases hd : y 0=d
    · by_cases hi : R.get ell=i <;> simp [merge,load,hd,hi,Ne.symm (R.off i),Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
    · have hit : R.get (y 0)=i ↔ y 0=R.put i := by
        constructor
        · intro e; exact (R.rightInv (y 0) hd).symm.trans (congrArg R.put e)
        · intro e; rw [e,R.leftInv]
      by_cases hi : R.get ell=i <;> by_cases on : y 0=R.put i <;>
        simp [merge,load,hd,hi,hit,on,R.leftInv,R.off i,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem project_cell {n : Nat} (hn : 0 < n) (D N C : Nat)
    (prev : ∀ (ps : List Nat) (x s : Schedule n), QMin ps x → D*makespan ps x ≤ N*makespan ps s)
    (ps : List Nat) (x y : Schedule (n+1)) (global : QMin ps x)
    (ok : makespan ps y ≤ C)
    (best : ∀ t : Schedule (n+1), makespan ps t ≤ C → energy ps y ≤ energy ps t)
    (ell peak i j : Fin (n+1)) (ne : i ≠ ell) (np : j ≠ peak) (pos : 0 < cell ps y x i j) :
    D*load ps x peak ≤ N*max C (2*load ps y ell) := by
  let P := remaining hn j
  let Y := remaining hn i
  let qs := mask ps x j
  let xs : Schedule n := fun k => P.get (x k)
  let ys := merge Y ell y
  have ext : liftAssignment P x xs = x := by
    funext k
    by_cases h : x k=j
    · simp [liftAssignment,h]
    · exact (if_neg h).trans (P.rightInv (x k) h)
  have reduced : QMin qs xs := by
    intro s
    have h := global (liftAssignment P x s)
    have old := lift_energy P ps x xs
    rw [ext] at old
    rw [old,lift_energy] at h
    exact Nat.le_of_add_le_add_left h
  have keep := load_kept P ps x xs (P.get peak)
  rw [ext,P.rightInv peak (Ne.symm np)] at keep
  have rem := mask_balance ps x y j i
  have part := capped_transfer ps y C ok best i ell
    (fun k => decide (y k=i ∧ x k=j)) (fun k hk => (of_decide_eq_true hk).1)
    (by rwa [weight_cell])
  rw [weight_cell] at part
  have fit : makespan qs ys ≤ max C (2*load ps y ell) := by
    apply maxF_le
    intro k
    change load (mask ps x j) (merge Y ell y) k ≤ _
    rw [merge_load]
    have upper := mask_balance ps x y j (Y.put k)
    by_cases e : Y.get ell=k
    · have align : Y.put k = ell := (congrArg Y.put e).symm.trans (Y.rightInv ell (Ne.symm ne))
      rw [if_pos e,align]
      rw [align] at upper
      omega
    · rw [if_neg e,Nat.add_zero]
      have h := Nat.le_trans (load_le_makespan ps y (Y.put k)) ok
      omega
  have kp := load_le_makespan qs xs (P.get peak)
  rw [keep]
  exact Nat.le_trans (Nat.mul_le_mul_left D kp) (Nat.le_trans (prev qs xs ys reduced) (Nat.mul_le_mul_left N fit))
end L2.W5

namespace L2.W5

/-- Deleting a nonpeak column permits two residual capped rows to share a machine. -/
theorem floor_or_bound {n : Nat} (hn : 0 < n) (D N C : Nat)
    (prev : ∀ (ps : List Nat) (x s : Schedule n), QMin ps x → D*makespan ps x ≤ N*makespan ps s)
    (ps : List Nat) (x y : Schedule (n+1)) (global : QMin ps x)
    (ok : makespan ps y ≤ C)
    (best : ∀ t : Schedule (n+1), makespan ps t ≤ C → energy ps y ≤ energy ps t)
    (ell peak : Fin (n+1)) (light : ∀ i, load ps y ell ≤ load ps y i)
    (large : C < load ps x peak) :
    D*load ps x peak ≤ N*max C (2*load ps y ell) := by
  let r := load ps y
  let c := load ps x
  let w := cell ps y x
  have mass : sumF (n+1) r = sumF (n+1) c := (sum_load ps y).trans (sum_load ps x).symm
  have cap (i) : r i ≤ C := Nat.le_trans (load_le_makespan ps y i) ok
  obtain ⟨q,minQ⟩ := Higher.min_index c peak
  have low : c q < C := by
    by_cases h : c q < C
    · exact h
    · exfalso
      have up := sumF_mono (n+1) cap
      have dn := Higher.sf_lt_of_lt_at (fun _ => C) c peak
        (fun i => by have := minQ i; omega) large
      omega
  obtain ⟨k,high⟩ : ∃ k, c q < r k := by
    by_cases e : ∃ k, c q < r k
    · exact e
    · exfalso
      have allSmall (i) : r i ≤ c q := by
        by_cases g : c q < r i
        · exact False.elim (e ⟨i,g⟩)
        · omega
      have up := sumF_mono (n+1) allSmall
      have dn := Higher.sf_lt_of_lt_at (fun _ => c q) c peak minQ
        (Nat.lt_trans low large)
      omega
  have distinct : ∃ k : Fin (n+1), k ≠ ell := by
    by_cases h : (0 : Fin (n+1)) = ell
    · refine ⟨Fin.last n,?_⟩
      intro e
      have v := congrArg Fin.val (e.trans h.symm)
      change n = 0 at v
      omega
    · exact ⟨0,h⟩
  obtain ⟨i,neq,ge⟩ : ∃ i, i ≠ ell ∧ c q < r i := by
    by_cases e : k=ell
    · subst k
      obtain ⟨i,ne⟩ := distinct
      exact ⟨i,ne,Nat.lt_of_lt_of_le high (light i)⟩
    · exact ⟨k,e,high⟩
  obtain ⟨j,np,pos⟩ : ∃ j, j ≠ peak ∧ 0 < w i j := by
    by_cases e : ∃ j, j ≠ peak ∧ 0 < w i j
    · exact e
    · exfalso
      have only := Higher.sf_one (w i) peak (fun j ne => by
        have h : ¬ 0 < w i j := fun pos => e ⟨j,ne,pos⟩
        omega)
      have row : sumF (n+1) (w i) = r i := Higher.row_sum ps y x i
      have eq : w i peak = r i := only.symm.trans row
      have part := Higher.weight_rest ps x y peak i
      rw [Higher.transpose_cell ps y x i peak] at part
      change _ + w i peak = c peak at part
      have limit := cap i
      change C < c peak at large
      have comp := global_transfer ps x global peak q
        (fun k => decide (x k=peak ∧ y k ≠ i)) (fun k hk => (of_decide_eq_true hk).1)
        (by omega)
      change c peak ≤ c q + _ at comp
      omega
  exact project_cell hn D N C prev ps x y global ok best ell peak i j neq np pos
end L2.W5

namespace L2.W5
open Higher
theorem interleaveCount {m : Nat} {x y : Fin m → Nat}
    (t : Operational x y) (light peak : Fin m) (u : Nat)
    (hi : ∀ i, y i ≤ u) (big : u < x peak)
    (sparse : ∀ i, i ≠ light → sumF m (fun j => if 0 < t.w i j then 1 else 0) ≤ 2)
    (middle : ∀ i j, i ≠ light → j ≠ peak → x j < y i)
    (above : ∀ j, j ≠ peak → y light < x j) : False := by
  let mark := fun (i j : Fin m) => if i ≠ light ∧ 0 < t.w i j then 1 else 0
  let rows := fun i => sumF m (mark i)
  let cols := fun j => sumF m (fun i => mark i j)
  have rowBound (i : Fin m) : rows i + (if light=i then 2 else 0) ≤ 2 := by
    by_cases e : light=i
    · subst i; simp [rows,mark,sumF_const]
    · simpa [rows,mark,e,Ne.symm e] using sparse i (Ne.symm e)
  have rowTop := sumF_mono m rowBound
  simp only [sumF_const,sumF_add,sumF_single] at rowTop
  have pos (j : Fin m) (h : y light < x j) : ∃ i, i ≠ light ∧ 0 < t.w i j := by
    by_cases existsI : ∃ i, i ≠ light ∧ 0 < t.w i j
    · exact existsI
    · exfalso
      have single := sf_one (fun i => t.w i j) light (by
        intro i ni; have g : ¬ 0 < t.w i j := fun z => existsI ⟨i,ni,z⟩ <;> omega)
      have bound := sf_object (t.w light) j
      rw [t.row] at bound
      rw [t.col] at single
      omega
  have colBound (j : Fin m) : 2 ≤ cols j + (if peak=j then 1 else 0) := by
    have increase : y light < x j := by
      by_cases e : j=peak
      · subst j; exact Nat.lt_of_le_of_lt (hi light) big
      · exact above j e
    obtain ⟨i,ni,pi⟩ := pos j increase
    by_cases e : peak=j
    · have h := sf_object (fun k => mark k j) i
      change mark i j ≤ cols j at h
      simp [mark,ni,pi] at h
      simp [e] <;> omega
    · obtain ⟨k,ki,nk,pk⟩ : ∃ k, k ≠ i ∧ k ≠ light ∧ 0 < t.w k j := by
        by_cases more : ∃ k, k ≠ i ∧ k ≠ light ∧ 0 < t.w k j
        · exact more
        · exfalso
          have part (k : Fin m) : t.w k j =
              (if i=k then t.w i j else 0) + (if light=k then t.w light j else 0) := by
            by_cases a : i=k
            · subst k; simp [Ne.symm ni]
            · by_cases b : light=k
              · subst k; simp [ni]
              · have z : ¬0<t.w k j := fun h => more ⟨k,Ne.symm a,Ne.symm b,h⟩
                simp [a,b] <;> omega
          have sum := sumF_congr part
          rw [t.col,sumF_add,sumF_single,sumF_single] at sum
          have mid := middle i j ni (Ne.symm e)
          rcases t.lock i light j ni with l|l <;> omega
      have two := sumF_mono m (f := fun l => (if i=l then 1 else 0)+(if k=l then 1 else 0))
        (g := fun l => mark l j) (by
          intro l
          by_cases h : i=l
          · subst l; simp [mark,ni,pi,ki]
          · by_cases g : k=l
            · subst l; simp [mark,nk,pk,Ne.symm ki]
            · simp [h,g])
      simp only [sumF_add,sumF_single] at two
      simpa [e,cols] using two
  have colBottom := sumF_mono m colBound
  simp only [sumF_const,sumF_add,sumF_single] at colBottom
  have equal : sumF m rows = sumF m cols := Higher.sf_swap m m mark
  omega


theorem pair_in_column {x y : Fin 4 → Nat} (t : BundleTable x y)
    (j : Fin 4) (above : y 0 < x j) (below : ∀ i : Fin 4, i ≠ 0 → x j < y i) :
    ∃ i k : Fin 4, i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k ∧ 0 < t.w i j ∧ 0 < t.w k j := by
  have C := t.col j
  have L := sf_object (t.w 0) j
  rw [t.row] at L
  change t.w 0 j + (t.w 1 j + (t.w 2 j + (t.w 3 j + 0))) = x j at C
  have h1 := t.lock 1 0 j (by decide)
  have h2 := t.lock 2 0 j (by decide)
  have h3 := t.lock 3 0 j (by decide)
  have b1 := below 1 (by decide)
  have b2 := below 2 (by decide)
  have b3 := below 3 (by decide)
  by_cases a : 0 < t.w 1 j
  · by_cases b : 0 < t.w 2 j
    · exact ⟨1,2,by decide,by decide,by decide,a,b⟩
    · exact ⟨1,3,by decide,by decide,by decide,a,by omega⟩
  · exact ⟨2,3,by decide,by decide,by decide,by omega,by omega⟩

theorem indices4 (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have v := i.isLt
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases h with h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- In the neighborhood of (2/3,1,1,1) two significant pieces on
each nonpeak machine conflict with a two- or three-cell peak. -/
theorem near_collision (x y : Fin 4 → Nat) (t : BundleTable x y)
    (C : Nat) (hi : ∀ i, y i ≤ C)
    (heavy : ∀ i : Fin 4, i ≠ 0 → y 1 ≤ y i)
    (top : ∀ j, x j ≤ x 3) (bot : ∀ j, x 0 ≤ x j)
    (big : 29*C < 25*x 3) (amin : 10*y 0 ≤ 7*C)
    (gap : 3*C+10*y 0 ≤ 10*y 1) (thin : 2*y 1 ≤ 3*y 0)
    (avg : x 3 + 3*x 0 ≤ y 0 + 3*C)
    (middle : ∀ j : Fin 4, j ≠ 3 → y 0 < x j ∧ x j < y 1 ∧
        10*x j < 9*C ∧ 50*x j + 50*y 0 < 50*y 1 + 29*C) : False := by
  let w := t.w
  let p := max (w 0 3) (max (w 1 3) (max (w 2 3) (w 3 3)))
  obtain ⟨i, pick⟩ : ∃ i : Fin 4, w i 3 = p := by
    by_cases h0 : w 0 3 = p
    · exact ⟨0,h0⟩
    · by_cases h1 : w 1 3 = p
      · exact ⟨1,h1⟩
      · by_cases h2 : w 2 3 = p
        · exact ⟨2,h2⟩
        · exact ⟨3,by dsimp [p] at *; omega⟩
  have pc (k : Fin 4) : w k 3 ≤ p ∧ w k 3 ≤ y 0 ∧
      (w k 3=0 ∨ x 3 ≤ x 0 + w k 3) := by
    have r := sf_object (t.w k) 3
    rw [t.row] at r
    have h := hi k
    have cmp := t.rest k 3 0 (by omega)
    have rr := t.rowRest k 3 0
    have cp := t.colPart k 3 0
    have proper : t.w k 3 ≤ y 0 := by
      by_cases same : k=0
      · subst k; omega
      · have ge := heavy k same
        omega
    have mx : w k 3 ≤ p := by
      rcases indices4 k with e|e|e|e <;> subst k <;> dsimp [p] <;> omega
    exact ⟨mx,proper,by dsimp [w]; omega⟩
  have P0 := pc 0
  have P1 := pc 1
  have P2 := pc 2
  have P3 := pc 3
  have PI := pc i
  have tot := t.col 3
  change w 0 3 + (w 1 3 + (w 2 3 + (w 3 3 + 0))) = x 3 at tot
  have peak_shape : (x 3 ≤ 2*p ∧ x 3 ≤ p+y 0) ∨
      (x 3 ≤ 3*p ∧ p+x 3 ≤ 2*x 0) := by
    rcases indices4 i with e|e|e|e <;> subst i <;>
      by_cases e0 : w 0 3=0 <;> by_cases e1 : w 1 3=0 <;>
      by_cases e2 : w 2 3=0 <;> by_cases e3 : w 3 3=0 <;> omega
  rcases peak_shape with two|three
  · have mid := middle 0 (by decide)
    obtain ⟨k,l,kn,ln,kl,pk,pl⟩ := pair_in_column t 0 mid.1
      (fun r nr => Nat.lt_of_lt_of_le mid.2.1 (heavy r nr))
    have R := t.part k 0 0 pk
    have S := t.part l 0 0 pl
    have hk := heavy k kn
    have hl := heavy l ln
    have sum : w k 0 + w l 0 ≤ x 0 := by
      have h := t.col 0
      change w 0 0 + (w 1 0 + (w 2 0 + (w 3 0 + 0))) = x 0 at h
      rcases indices4 k with e|e|e|e <;> subst k <;>
        rcases indices4 l with f|f|f|f <;> subst l <;>
        first | contradiction | omega
    have sw := t.swap i k 3 0 (by decide)
    have jo := t.join i k 3 0 (by decide)
    change w i 3 ≤ w k 0 ∨ x 3+w k 0 ≤ x 0+w i 3 at sw
    change w i 3+w k 0 ≤ x 0 ∨ x 3 ≤ w i 3+w k 0 at jo
    change y k ≤ y 0+w k 0 at R
    change y l ≤ y 0+w l 0 at S
    omega
  · apply interleaveCount t.toOperational 0 3 C hi (by omega)
    · intro k kn
      have ge := heavy k kn
      have bound (j : Fin 4) (nj : j ≠ 3) (pos : 0 < w k j) : p ≤ w k j := by
        have h := t.part k j 0 pos
        change y k ≤ y 0+w k j at h
        have sw := t.swap i k 3 j (Ne.symm nj)
        change w i 3 ≤ w k j ∨ x 3+w k j ≤ x j+w i 3 at sw
        have lim := middle j nj
        omega
      have c0 := bound 0 (by decide)
      have c1 := bound 1 (by decide)
      have c2 := bound 2 (by decide)
      have c3 := t.colPart k 3 0
      change 0 < w k 3 → x 3 ≤ x 0 + w k 3 at c3
      have row := t.row k
      change w k 0+(w k 1+(w k 2+(w k 3+0)))=y k at row
      have cap := hi k
      change (if 0<w k 0 then 1 else 0)+((if 0<w k 1 then 1 else 0)+
        ((if 0<w k 2 then 1 else 0)+((if 0<w k 3 then 1 else 0)+0))) ≤ 2
      split <;> split <;> split <;> split <;> omega
    · intro i j ni nj
      exact Nat.lt_of_lt_of_le (middle j nj).2.1 (heavy i ni)
    · intro j nj
      exact (middle j nj).1
end L2.W5

namespace L2.W5

theorem exclude_peak (n k H X S E : Int) (hn : 0 < n) (hk : 0 < k)
    (big : H < k*X) (center : k*S ≤ (n+1)*H)
    (cs : n*(X*X)+(S-X)*(S-X) ≤ n*E)
    (cert : 0 ≤ n*H*H+(k*S-H)*(k*S-H)-(n*k*k)*E) : False := by
  have P := Int.mul_le_mul_of_nonneg_left cs (Int.mul_nonneg (Int.le_of_lt hk) (Int.le_of_lt hk))
  apply W4.peak_contradiction n H (k*X) (k*S) (k*k*E) hn big center
  · calc
      _ = (k*k)*(n*(X*X)+(S-X)*(S-X)) := by grind only
      _ ≤ (k*k)*(n*E) := P
      _ = _ := by grind only
  · have eq : n*(k*k*E) = (n*k*k)*E := by grind only
    rwa [eq]

theorem exclude_side (n k H z X t S E : Int) (hn : 0 < n) (hk : 0 < k)
    (big : H < k*X)
    (cs : n*(X*X+t*t)+(S-X-t)*(S-X-t) ≤ n*E)
    (cert : 0 ≤ n*H*H+n*z*z+(k*S-H-z)*(k*S-H-z)-(n*k*k)*E)
    (gx : 0 ≤ (n+1)*H+z-k*S)
    (side : (k*t ≤ z ∧ (n+1)*z+H ≤ k*S) ∨ (z ≤ k*t ∧ k*S ≤ (n+1)*z+H)) :
    False := by
  have P := Int.mul_le_mul_of_nonneg_left cs (Int.mul_nonneg (Int.le_of_lt hk) (Int.le_of_lt hk))
  apply W4.remove_one n H (k*X) z (k*t) (k*S) (k*k*E) hn big
  · calc
      _ = (k*k)*(n*(X*X+t*t)+(S-X-t)*(S-X-t)) := by grind only
      _ ≤ (k*k)*(n*E) := P
      _ = _ := by grind only
  · have eq : n*H*H+(k*S-z-H)*(k*S-z-H)-n*(k*k*E-z*z) =
        n*H*H+n*z*z+(k*S-H-z)*(k*S-H-z)-(n*k*k)*E := by grind only
    rwa [eq]
  · exact gx
  · exact side

end L2.W5
