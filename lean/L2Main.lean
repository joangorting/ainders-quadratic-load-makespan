import L2Core
import L2Balanced
import L2Sorted4
import L2Sorted5
import L2Sorted6

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

namespace L2.W5

/-- Lift the numerical theorem on sorted rows to every finite job list.
The projection is used only under a strict violation of the proposed bound. -/
private theorem lift_bound {n : Nat} (hn : 0 < n) (D N d h A B : Nat)
    (prev : ∀ (ps : List Nat) (x s : Schedule n), QMin ps x →
      D*makespan ps x ≤ N*makespan ps s)
    (over : ∀ C X : Nat, h*C < d*X → C < X)
    (getFloor : ∀ C X a U : Nat, U ≤ C → h*C < d*X →
      D*X ≤ N*max C (2*a) → A*U ≤ B*a)
    (numerical : ∀ (x y : Fin (n+1) → Nat),
      (∀ i j : Fin (n+1), i.val ≤ j.val → x i ≤ x j) →
      (∀ i j : Fin (n+1), i.val ≤ j.val → y i ≤ y j) →
      A*y (Fin.last n) ≤ B*y 0 → sumF (n+1) x = sumF (n+1) y →
      sumF (n+1) (fun j => x j*x j) ≤ sumF (n+1) (fun i => y i*y i) →
      BundleTable x y → d*x (Fin.last n) ≤ h*y (Fin.last n))
    (ps : List Nat) (x s : Schedule (n+1)) (opt : QMin ps x) :
    d*makespan ps x ≤ h*makespan ps s := by
  let C := makespan ps s
  obtain ⟨y, ok, best⟩ := cap_min_exists ps C s (Nat.le_refl _)
  obtain ⟨Y⟩ := W4.chart_exists (load ps y)
  obtain ⟨X⟩ := W4.chart_exists (load ps x)
  let ell := Y.ix 0
  let peak := X.ix (Fin.last n)
  have light (i) : load ps y ell ≤ load ps y i := by
    obtain ⟨k,rfl⟩ := Y.onto i
    exact Y.ordered 0 k (Nat.zero_le _)
  have atTop : makespan ps x ≤ load ps x peak := by
    apply maxF_le
    intro i
    obtain ⟨k,rfl⟩ := X.onto i
    exact X.ordered k (Fin.last n) (by have := k.isLt; change _ ≤ n; omega)
  suffices bound : d*load ps x peak ≤ h*C from Nat.le_trans (Nat.mul_le_mul_left d atTop) bound
  by_cases good : d*load ps x peak ≤ h*C
  · exact good
  have large : h*C < d*load ps x peak := by omega
  have floor := floor_or_bound hn D N C prev ps x y opt ok best ell peak light
    (over C _ large)
  have last : load ps y (Y.ix (Fin.last n)) ≤ C := Nat.le_trans (load_le_makespan ps y _) ok
  have mass : sumF (n+1) (fun j => load ps x (X.ix j)) =
      sumF (n+1) (fun i => load ps y (Y.ix i)) := by
    rw [X.total (load ps x),Y.total (load ps y),sum_load,sum_load]
  have en : sumF (n+1) (fun j => load ps x (X.ix j)*load ps x (X.ix j)) ≤
      sumF (n+1) (fun i => load ps y (Y.ix i)*load ps y (Y.ix i)) := by
    calc
      _ = energy ps x := X.total _
      _ ≤ energy ps y := opt y
      _ = _ := (Y.total _).symm
  have g := numerical _ _ X.ordered Y.ordered (getFloor C _ _ _ last large floor)
    mass en (sortedTable Y X (scheduleTable ps x y C opt ok best))
  exact Nat.le_trans g (Nat.mul_le_mul_left h last)

/-- If a lightest capped row fits twice into the cap, deletion keeps the three-machine bound.
This includes the four-row equality profile in the former numerical relaxation. -/
theorem half_row4 (ps : List Nat) (x y : Schedule 4) (C : Nat) (hx : QMin ps x)
    (under : makespan ps y ≤ C)
    (capped : ∀ t : Schedule 4, makespan ps t ≤ C → energy ps y ≤ energy ps t)
    (ell : Fin 4) (least : ∀ i, load ps y ell ≤ load ps y i)
    (half : 2*load ps y ell ≤ C) : 12*makespan ps x ≤ 13*C := by
  obtain ⟨A⟩ := W4.chart_exists (load ps x)
  have mx : makespan ps x ≤ load ps x (A.ix 3) := by
    apply maxF_le
    intro i
    obtain ⟨k,rfl⟩ := A.onto i
    exact A.ordered k 3 (by have := k.isLt; change _ ≤ 3; omega)
  by_cases over : C < load ps x (A.ix 3)
  · have H := floor_or_bound (n := 3) (by decide) 12 13 C m_eq_3_upper ps x y hx under capped
      ell (A.ix 3) least over
    omega
  · omega

/-- Scaled load vectors at the 8/7 target. They pass mass and energy, and
two offered peak cells of 69 fill the light rows. This is a relaxation control. -/
theorem load_control4 :
    (138+80+80+80 : Nat) = 69+69+120+120 ∧
    (138*138+3*80*80 : Nat) < 2*69*69+2*120*120 ∧
    (8*120 : Nat) < 7*138 ∧ (2*69 : Nat) = 138 := by decide

/-- Worst-tie comparison against an arbitrary feasible assignment on 4 machines. -/
theorem m4_upper (ps : List Nat) (x s : Schedule 4) (opt : QMin ps x) :
    25*makespan ps x ≤ 29*makespan ps s :=
  lift_bound (n := 3) (by decide) 12 13 25 29 174 325
    m_eq_3_upper (by intro C X over; omega)
    (by intro C X a U cap over projected; omega) sorted4 ps x s opt

theorem rational_m4_upper (ps : List JobFraction) (x s : Schedule 4) (opt : rationalQMin ps x) :
    within 25 29 (rationalMakespan ps x) (rationalMakespan ps s) :=
  (rational_makespan_iff ps x s 25 29).2
    (m4_upper _ x s ((rationalQMin_iff ps x).1 opt))

/-- Worst-tie comparison against an arbitrary feasible assignment on 5 machines. -/
theorem m5_upper (ps : List Nat) (x s : Schedule 5) (opt : QMin ps x) :
    80*makespan ps x ≤ 99*makespan ps s :=
  lift_bound (n := 4) (by decide) 25 29 80 99 495 928
    m4_upper (by intro C X over; omega)
    (by intro C X a U cap over projected; omega) sorted5 ps x s opt

theorem rational_m5_upper (ps : List JobFraction) (x s : Schedule 5) (opt : rationalQMin ps x) :
    within 80 99 (rationalMakespan ps x) (rationalMakespan ps s) :=
  (rational_makespan_iff ps x s 80 99).2
    (m5_upper _ x s ((rationalQMin_iff ps x).1 opt))

/-- Worst-tie comparison against an arbitrary feasible assignment on 6 machines. -/
theorem m6_upper (ps : List Nat) (x s : Schedule 6) (opt : QMin ps x) :
    100*makespan ps x ≤ 129*makespan ps s :=
  lift_bound (n := 5) (by decide) 80 99 100 129 86 165
    m5_upper (by intro C X over; omega)
    (by intro C X a U cap over projected; omega) sorted6 ps x s opt

theorem rational_m6_upper (ps : List JobFraction) (x s : Schedule 6) (opt : rationalQMin ps x) :
    within 100 129 (rationalMakespan ps x) (rationalMakespan ps s) :=
  (rational_makespan_iff ps x s 100 129).2
    (m6_upper _ x s ((rationalQMin_iff ps x).1 opt))
end L2.W5

#print axioms L2.W5.half_row4
#print axioms L2.W5.load_control4
#print axioms L2.m_eq_3_upper
#print axioms L2.W5.floor_or_bound
#print axioms L2.clearDenominators_correct
#print axioms L2.W5.m4_upper
#print axioms L2.W5.rational_m4_upper
#print axioms L2.W5.m5_upper
#print axioms L2.W5.rational_m5_upper
#print axioms L2.W5.m6_upper
#print axioms L2.W5.rational_m6_upper
#print axioms L2.W5.balanced4_upper
#print axioms L2.W5.balanced4_attained
#print axioms L2.W5.rational_balanced4_upper
#print axioms L2.W5.balanced5_upper
#print axioms L2.W5.balanced5_attained
#print axioms L2.W5.rational_balanced5_upper
