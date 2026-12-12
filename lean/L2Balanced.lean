import L2Cauchy
import L2Core

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

namespace L2.W5

private theorem spread4 (x y : Fin 4 → Nat)
    (ordY : ∀ i j : Fin 4, i.val ≤ j.val → y i ≤ y j)
    (mass : sumF 4 x = sumF 4 y)
    (ener : sumF 4 (fun j => x j*x j) ≤ sumF 4 (fun i => y i*y i)) :
    2*x 3+1*y 0 ≤ 3*y 3 := by
  by_cases good : 2*x 3+1*y 0 ≤ 3*y 3
  · exact good
  exfalso
  let a : Int := y 0
  let b : Int := y 1
  let c : Int := y 2
  let d : Int := y 3
  let v0 : Int := x 0
  let v1 : Int := x 1
  let v2 : Int := x 2
  let X : Int := x 3
  have nonneg : 0 ≤ a := by dsimp [a]; omega
  have oa : a ≤ b := Int.ofNat_le.mpr (ordY 0 1 (by decide))
  have ob : b ≤ c := Int.ofNat_le.mpr (ordY 1 2 (by decide))
  have oc : c ≤ d := Int.ofNat_le.mpr (ordY 2 3 (by decide))
  change (x 0+(x 1+(x 2+(x 3+0)))) = (y 0+(y 1+(y 2+(y 3+0)))) at mass
  change (x 0*x 0+(x 1*x 1+(x 2*x 2+(x 3*x 3+0)))) ≤ (y 0*y 0+(y 1*y 1+(y 2*y 2+(y 3*y 3+0)))) at ener
  have work := congrArg (fun z : Nat => (z : Int)) mass
  have en := Int.ofNat_le.mpr ener
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_zero,Int.add_zero] at work en
  have total : v0+v1+v2+X = a+b+c+d := by dsimp [v0,v1,v2,X,a,b,c,d]; omega
  have squares : v0*v0+v1*v1+v2*v2+X*X ≤ a*a+b*b+c*c+d*d := by dsimp [v0,v1,v2,X,a,b,c,d]; omega
  have allCS : 3*(X*X)+((a+b+c+d)-X)*((a+b+c+d)-X) ≤ 3*(a*a+b*b+c*c+d*d) := by
    have H := Cauchy.cauchy [v0,v1,v2] 3 (by decide) rfl
    have G : (v0+v1+v2)*(v0+v1+v2) ≤ 3*(v0*v0+v1*v1+v2*v2) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d)-X = v0+v1+v2 := by omega
    rw [R]
    omega
  have large : 3*d-1*a < 2*X := by dsimp [d,a,X]; omega
  apply exclude_peak 3 2 (3*d-1*a) X (a+b+c+d) (a*a+b*b+c*c+d*d) (by decide) (by decide) large (by omega) allCS
  cone_certificate 1 [a,-a+b,-b+c,-c+d] [[0,0,0,0],[0,0,12,24],[0,0,4,28],[0,0,0,16]]

/-- Sharp on instances admitting a makespan-optimal comparison with the stated fill. -/
theorem balanced4_upper (ps : List Nat) (x y : Schedule 4) (opt : QMin ps x)
    (fill : ∀ i, 7*makespan ps y ≤ 9*load ps y i) :
    9*makespan ps x ≤ 10*makespan ps y := by
  obtain ⟨A⟩ := W4.chart_exists (load ps y)
  obtain ⟨B⟩ := W4.chart_exists (load ps x)
  have mx : makespan ps x ≤ load ps x (B.ix 3) := by
    apply maxF_le
    intro i
    obtain ⟨j,rfl⟩ := B.onto i
    exact B.ordered j 3 (by have := j.isLt; change _ ≤ 3; omega)
  have upper := load_le_makespan ps y (A.ix 3)
  have lower := fill (A.ix 0)
  have h := spread4 (fun j => load ps x (B.ix j)) (fun i => load ps y (A.ix i))
    A.ordered (by rw [B.total (load ps x),A.total (load ps y),sum_load,sum_load])
    (calc _ = energy ps x := B.total _
          _ ≤ energy ps y := opt y
          _ = _ := (A.total _).symm)
  omega

theorem balanced4_attained :
    ∃ (ps : List Nat) (x y : Schedule 4), QMin ps x ∧ CMin ps y ∧
      (∀ i, 7*makespan ps y ≤ 9*load ps y i) ∧
      0 < makespan ps y ∧ 9*makespan ps x = 10*makespan ps y := by
  refine ⟨fourTie.jobs,fourTie.high,fourTie.capped,fourTie.certificate.1,
    fourTie.certificate.2.1,?_,?_,?_⟩ <;> decide

theorem rational_balanced4_upper (ps : List JobFraction) (x y : Schedule 4)
    (opt : rationalQMin ps x)
    (fill : ∀ i, within 7 9 (rationalMakespan ps y) (rationalLoad ps y i)) :
    within 9 10 (rationalMakespan ps x) (rationalMakespan ps y) := by
  apply (rational_makespan_iff ps x y 9 10).2
  apply balanced4_upper _ x y ((rationalQMin_iff ps x).1 opt)
  intro i
  exact (Nat.mul_le_mul_right_iff (clearDenominators ps).positive).1 (fill i)

private theorem spread5 (x y : Fin 5 → Nat)
    (ordY : ∀ i j : Fin 5, i.val ≤ j.val → y i ≤ y j)
    (mass : sumF 5 x = sumF 5 y)
    (ener : sumF 5 (fun j => x j*x j) ≤ sumF 5 (fun i => y i*y i)) :
    5*x 4+3*y 0 ≤ 8*y 4 := by
  by_cases good : 5*x 4+3*y 0 ≤ 8*y 4
  · exact good
  exfalso
  let a : Int := y 0
  let b : Int := y 1
  let c : Int := y 2
  let d : Int := y 3
  let e : Int := y 4
  let v0 : Int := x 0
  let v1 : Int := x 1
  let v2 : Int := x 2
  let v3 : Int := x 3
  let X : Int := x 4
  have nonneg : 0 ≤ a := by dsimp [a]; omega
  have oa : a ≤ b := Int.ofNat_le.mpr (ordY 0 1 (by decide))
  have ob : b ≤ c := Int.ofNat_le.mpr (ordY 1 2 (by decide))
  have oc : c ≤ d := Int.ofNat_le.mpr (ordY 2 3 (by decide))
  have od : d ≤ e := Int.ofNat_le.mpr (ordY 3 4 (by decide))
  change (x 0+(x 1+(x 2+(x 3+(x 4+0))))) = (y 0+(y 1+(y 2+(y 3+(y 4+0))))) at mass
  change (x 0*x 0+(x 1*x 1+(x 2*x 2+(x 3*x 3+(x 4*x 4+0))))) ≤ (y 0*y 0+(y 1*y 1+(y 2*y 2+(y 3*y 3+(y 4*y 4+0))))) at ener
  have work := congrArg (fun z : Nat => (z : Int)) mass
  have en := Int.ofNat_le.mpr ener
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_zero,Int.add_zero] at work en
  have total : v0+v1+v2+v3+X = a+b+c+d+e := by dsimp [v0,v1,v2,v3,X,a,b,c,d,e]; omega
  have squares : v0*v0+v1*v1+v2*v2+v3*v3+X*X ≤ a*a+b*b+c*c+d*d+e*e := by dsimp [v0,v1,v2,v3,X,a,b,c,d,e]; omega
  have allCS : 4*(X*X)+((a+b+c+d+e)-X)*((a+b+c+d+e)-X) ≤ 4*(a*a+b*b+c*c+d*d+e*e) := by
    have H := Cauchy.cauchy [v0,v1,v2,v3] 4 (by decide) rfl
    have G : (v0+v1+v2+v3)*(v0+v1+v2+v3) ≤ 4*(v0*v0+v1*v1+v2*v2+v3*v3) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d+e)-X = v0+v1+v2+v3 := by omega
    rw [R]
    omega
  have large : 8*e-3*a < 5*X := by dsimp [e,a,X]; omega
  apply exclude_peak 4 5 (8*e-3*a) X (a+b+c+d+e) (a*a+b*b+c*c+d*d+e*e) (by decide) (by decide) large (by omega) allCS
  cone_certificate 1 [a,-a+b,-b+c,-c+d,-d+e] [[0,0,0,0,0],[0,0,80,160,240],[0,0,5,140,270],[0,0,0,60,300],[0,0,0,0,165]]

/-- Sharp on instances admitting a makespan-optimal comparison with the stated fill. -/
theorem balanced5_upper (ps : List Nat) (x y : Schedule 5) (opt : QMin ps x)
    (fill : ∀ i, 19*makespan ps y ≤ 24*load ps y i) :
    8*makespan ps x ≤ 9*makespan ps y := by
  obtain ⟨A⟩ := W4.chart_exists (load ps y)
  obtain ⟨B⟩ := W4.chart_exists (load ps x)
  have mx : makespan ps x ≤ load ps x (B.ix 4) := by
    apply maxF_le
    intro i
    obtain ⟨j,rfl⟩ := B.onto i
    exact B.ordered j 4 (by have := j.isLt; change _ ≤ 4; omega)
  have upper := load_le_makespan ps y (A.ix 4)
  have lower := fill (A.ix 0)
  have h := spread5 (fun j => load ps x (B.ix j)) (fun i => load ps y (A.ix i))
    A.ordered (by rw [B.total (load ps x),A.total (load ps y),sum_load,sum_load])
    (calc _ = energy ps x := B.total _
          _ ≤ energy ps y := opt y
          _ = _ := (A.total _).symm)
  omega

theorem balanced5_attained :
    ∃ (ps : List Nat) (x y : Schedule 5), QMin ps x ∧ CMin ps y ∧
      (∀ i, 19*makespan ps y ≤ 24*load ps y i) ∧
      0 < makespan ps y ∧ 8*makespan ps x = 9*makespan ps y := by
  refine ⟨fiveTie.jobs,fiveTie.high,fiveTie.capped,fiveTie.certificate.1,
    fiveTie.certificate.2.1,?_,?_,?_⟩ <;> decide

theorem rational_balanced5_upper (ps : List JobFraction) (x y : Schedule 5)
    (opt : rationalQMin ps x)
    (fill : ∀ i, within 19 24 (rationalMakespan ps y) (rationalLoad ps y i)) :
    within 8 9 (rationalMakespan ps x) (rationalMakespan ps y) := by
  apply (rational_makespan_iff ps x y 8 9).2
  apply balanced5_upper _ x y ((rationalQMin_iff ps x).1 opt)
  intro i
  exact (Nat.mul_le_mul_right_iff (clearDenominators ps).positive).1 (fill i)


end L2.W5
