import L2Cauchy
import L2Core
import L2CertM6A
import L2CertM6B
import L2CertM6C

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

namespace L2.W5

theorem sorted6 (x y : Fin 6 → Nat)
    (ordX : ∀ i j : Fin 6, i.val ≤ j.val → x i ≤ x j)
    (ordY : ∀ i j : Fin 6, i.val ≤ j.val → y i ≤ y j)
    (floorY : 86*y 5 ≤ 165*y 0)
    (mass : sumF 6 x = sumF 6 y)
    (ener : sumF 6 (fun j => x j*x j) ≤ sumF 6 (fun i => y i*y i))
    (t : BundleTable x y) : 100*x 5 ≤ 129*y 5 := by
  by_cases good : 100*x 5 ≤ 129*y 5
  · exact good
  exfalso
  let a : Int := y 0
  let b : Int := y 1
  let c : Int := y 2
  let d : Int := y 3
  let e : Int := y 4
  let f : Int := y 5
  let v0 : Int := x 0
  let v1 : Int := x 1
  let v2 : Int := x 2
  let v3 : Int := x 3
  let v4 : Int := x 4
  let X : Int := x 5
  have large : 129*f < 100*X := by dsimp [f,X]; omega
  have floor : 86*f ≤ 165*a := by dsimp [f,a]; omega
  have nonneg : 0 ≤ a := by dsimp [a]; omega
  have oa : a ≤ b := Int.ofNat_le.mpr (ordY 0 1 (by decide))
  have ov0 : v0 ≤ v1 := Int.ofNat_le.mpr (ordX 0 1 (by decide))
  have ob : b ≤ c := Int.ofNat_le.mpr (ordY 1 2 (by decide))
  have ov1 : v1 ≤ v2 := Int.ofNat_le.mpr (ordX 1 2 (by decide))
  have oc : c ≤ d := Int.ofNat_le.mpr (ordY 2 3 (by decide))
  have ov2 : v2 ≤ v3 := Int.ofNat_le.mpr (ordX 2 3 (by decide))
  have od : d ≤ e := Int.ofNat_le.mpr (ordY 3 4 (by decide))
  have ov3 : v3 ≤ v4 := Int.ofNat_le.mpr (ordX 3 4 (by decide))
  have oe : e ≤ f := Int.ofNat_le.mpr (ordY 4 5 (by decide))
  have ov4 : v4 ≤ X := Int.ofNat_le.mpr (ordX 4 5 (by decide))
  change (x 0+(x 1+(x 2+(x 3+(x 4+(x 5+0)))))) = (y 0+(y 1+(y 2+(y 3+(y 4+(y 5+0)))))) at mass
  change (x 0*x 0+(x 1*x 1+(x 2*x 2+(x 3*x 3+(x 4*x 4+(x 5*x 5+0)))))) ≤ (y 0*y 0+(y 1*y 1+(y 2*y 2+(y 3*y 3+(y 4*y 4+(y 5*y 5+0)))))) at ener
  have work := congrArg (fun z : Nat => (z : Int)) mass
  have en := Int.ofNat_le.mpr ener
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_zero,Int.add_zero] at work en
  have total : v0+v1+v2+v3+v4+X = a+b+c+d+e+f := by
    dsimp [v0,v1,v2,v3,v4,X,a,b,c,d,e,f]; simpa only [Int.add_assoc] using work
  have squares : v0*v0+v1*v1+v2*v2+v3*v3+v4*v4+X*X ≤ a*a+b*b+c*c+d*d+e*e+f*f := by
    dsimp [v0,v1,v2,v3,v4,X,a,b,c,d,e,f]; simpa only [Int.add_assoc] using en
  clear mass ener work en
  have allCS : 5*(X*X)+((a+b+c+d+e+f)-X)*((a+b+c+d+e+f)-X) ≤ 5*(a*a+b*b+c*c+d*d+e*e+f*f) := by
    have H := Cauchy.cauchy [v0,v1,v2,v3,v4] 5 (by decide) rfl
    have G : (v0+v1+v2+v3+v4)*(v0+v1+v2+v3+v4) ≤ 5*(v0*v0+v1*v1+v2*v2+v3*v3+v4*v4) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d+e+f)-X = v0+v1+v2+v3+v4 := by omega
    rw [R]
    omega
  have fails : ¬ (0 ≤ 5*(129*f)*(129*f)+(100*(a+b+c+d+e+f)-(129*f))*(100*(a+b+c+d+e+f)-(129*f))-50000*(a*a+b*b+c*c+d*d+e*e+f*f)) := by
    intro cert
    exact exclude_peak 5 100 (129*f) X (a+b+c+d+e+f) (a*a+b*b+c*c+d*d+e*e+f*f) (by decide) (by decide)
      large (by omega) allCS (by simpa using cert)
  have loCS : 4*(X*X+v0*v0)+((a+b+c+d+e+f)-X-v0)*((a+b+c+d+e+f)-X-v0) ≤ 4*(a*a+b*b+c*c+d*d+e*e+f*f) := by
    have H := Cauchy.cauchy [v1,v2,v3,v4] 4 (by decide) rfl
    have G : (v1+v2+v3+v4)*(v1+v2+v3+v4) ≤ 4*(v1*v1+v2*v2+v3*v3+v4*v4) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d+e+f)-X-v0 = v1+v2+v3+v4 := by omega
    rw [R]
    omega
  have hiCS : 4*(X*X+v4*v4)+((a+b+c+d+e+f)-X-v4)*((a+b+c+d+e+f)-X-v4) ≤ 4*(a*a+b*b+c*c+d*d+e*e+f*f) := by
    have H := Cauchy.cauchy [v0,v1,v2,v3] 4 (by decide) rfl
    have G : (v0+v1+v2+v3)*(v0+v1+v2+v3) ≤ 4*(v0*v0+v1*v1+v2*v2+v3*v3) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d+e+f)-X-v4 = v0+v1+v2+v3 := by omega
    rw [R]
    omega
  have heavy (i : Fin 6) (ni : i ≠ 0) : y 1 ≤ y i := by
    apply ordY
    have h : i.val ≠ 0 := fun h => ni (Fin.ext h)
    change 1 ≤ i.val
    omega
  have before (j : Fin 6) (nj : j ≠ 5) : x j ≤ x 4 := by
    apply ordX
    have h : j.val ≠ 5 := fun h => nj (Fin.ext h)
    have v := j.isLt
    change j.val ≤ 4
    omega
  have capY (i : Fin 6) : y i ≤ y 5 := ordY i 5 (by have := i.isLt; change _ ≤ 5; omega)
  have maxX (i : Fin 6) : x i ≤ x 5 := ordX i 5 (by have := i.isLt; change _ ≤ 5; omega)
  have minX (i : Fin 6) : x 0 ≤ x i := ordX 0 i (Nat.zero_le _)
  by_cases wide : 3*a+f < 3*b
  · have lowSide : a < v0 := by
      by_cases good : a < v0
      · exact good
      exfalso
      apply exclude_side 4 100 (129*f) (100*a) X v0 (a+b+c+d+e+f) (a*a+b*b+c*c+d*d+e*e+f*f) (by decide) (by decide) (by omega) loCS
      · have cert := hiLight6 a b c d e f nonneg oa ob oc od oe floor (by omega)
        simpa using cert
      · omega
      · exact Or.inl ⟨by omega,by omega⟩
    have highSide : v4 < b := by
      by_cases good : v4 < b
      · exact good
      exfalso
      apply exclude_side 4 100 (129*f) (100*b) X v4 (a+b+c+d+e+f) (a*a+b*b+c*c+d*d+e*e+f*f) (by decide) (by decide) (by omega) hiCS
      · have cert := hiSecond6 a b c d e f nonneg oa ob oc od oe floor (by omega)
        simpa using cert
      · omega
      · exact Or.inr ⟨by omega,by omega⟩
    apply W4.interleaving_impossible t.toOperational 0 5 (y 5) capY (by dsimp [X,f] at large; omega)
    · intro i ni
      have hh := heavy i ni
      dsimp [a,b,f] at wide
      have ceiling := capY 1
      omega
    · intro i j ni nj
      have hh := heavy i ni
      have jj := before j nj
      dsimp [v4,b] at highSide
      omega
    · intro j nj
      have h := minX j
      dsimp [a,v0] at lowSide
      omega
  · let p (i : Fin 6) : Nat := t.w i 5
    have limits (i : Fin 6) : (p i : Int) ≤ (y i : Int) ∧ (p i : Int) ≤ v0 ∧
        ((p i : Int)=0 ∨ X ≤ v0+(p i : Int)) ∧ ((p i : Int) ≤ a ∨ p i = y i) := by
      have row := Higher.sf_object (t.w i) 5
      rw [t.row] at row
      have hh := capY i
      have prop : t.w i 5 < x 5 := by
        have hx5 : y 5 < x 5 := by clear total squares allCS fails loCS hiCS floor wide; omega
        exact Nat.lt_of_le_of_lt (Nat.le_trans row hh) hx5
      have room := t.rest i 5 0 prop
      have cell := t.colPart i 5 0
      have rest := t.rowRest i 5 0
      refine ⟨Int.ofNat_le.mpr row, Int.ofNat_le.mpr room, ?_, ?_⟩
      · by_cases h : t.w i 5 = 0
        · exact Or.inl (congrArg Nat.cast h)
        · exact Or.inr (by simpa only [Int.natCast_add] using Int.ofNat_le.mpr (cell (Nat.pos_of_ne_zero h)))
      · by_cases h : t.w i 5 = y i
        · exact Or.inr h
        · exact Or.inl (Int.ofNat_le.mpr (rest (Nat.lt_of_le_of_ne row h)))
    have sumP := t.col 5
    change p 0+(p 1+(p 2+(p 3+(p 4+(p 5+0))))) = x 5 at sumP
    have pv (i : Fin 6) : (p i : Int) ≤ v0 := (limits i).2.1
    have py (i : Fin 6) : (p i : Int) ≤ (y i : Int) := (limits i).1
    have pnz (i : Fin 6) (h : p i ≠ 0) : X ≤ v0 + (p i : Int) := by
      rcases (limits i).2.2.1 with z | z
      · exact absurd (Int.ofNat.inj z) h
      · exact z
    have pfull (i : Fin 6) (h : ¬ (p i : Int) ≤ a) : (p i : Int) = (y i : Int) := by
      rcases (limits i).2.2.2 with z | z
      · exact absurd z h
      · exact congrArg Nat.cast z
    have pSum : (p 0 : Int)+(p 1 : Int)+(p 2 : Int)+(p 3 : Int)+(p 4 : Int)+(p 5 : Int) = X := by
      have h := congrArg (fun z : Nat => (z : Int)) sumP
      simp only [Int.natCast_add, Int.natCast_zero, Int.add_zero] at h
      dsimp [X]; simpa only [Int.add_assoc] using h
    have hwide : 0 ≤ 3*a - 3*b + f := by clear total squares allCS loCS hiCS sumP pSum limits; omega
    have no_many (_ : Unit) (F : 0 < 300*a+300*b+300*c+300*d+300*e-1377*f) : False := fails (many6 a b c d e f nonneg oa ob oc od oe floor hwide F)
    have no_small (_ : Unit) (F : 0 < 200*a-129*f) : False := fails (small6 a b c d e f nonneg oa ob oc od oe floor hwide F)
    have no_one0 (F1 : 0 < 200*a-129*f) (F2 : 0 < -400*a+100*b+100*c+100*d+100*e-29*f) : False := fails (one06 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_one1 (F1 : 0 < 100*a+100*b-129*f) (F2 : 0 < 100*a-400*b+100*c+100*d+100*e-29*f) : False := fails (one16 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_one2 (F1 : 0 < 100*a+100*c-129*f) (F2 : 0 < 100*a+100*b-400*c+100*d+100*e-29*f) : False := fails (one26 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_one3 (F1 : 0 < 100*a+100*d-129*f) (F2 : 0 < 100*a+100*b+100*c-400*d+100*e-29*f) : False := fails (one36 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_one4 (F1 : 0 < 100*a+100*e-129*f) (F2 : 0 < 100*a+100*b+100*c+100*d-400*e-29*f) : False := fails (one46 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_one5 (F1 : 0 < 100*a-29*f) (F2 : 0 < 100*a+100*b+100*c+100*d+100*e-529*f) : False := fails (one56 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both01 (F1 : 0 < 100*a+100*b-129*f) (F2 : 0 < 100*a-400*b+100*c+100*d+100*e-29*f) : False := fails (both016 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both02 (F1 : 0 < 100*a+100*c-129*f) (F2 : 0 < 100*a+100*b-400*c+100*d+100*e-29*f) : False := fails (both026 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both03 (F1 : 0 < 100*a+100*d-129*f) (F2 : 0 < 100*a+100*b+100*c-400*d+100*e-29*f) : False := fails (both036 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both04 (F1 : 0 < 100*a+100*e-129*f) (F2 : 0 < 100*a+100*b+100*c+100*d-400*e-29*f) : False := fails (both046 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both05 (F1 : 0 < 100*a-29*f) (F2 : 0 < 100*a+100*b+100*c+100*d+100*e-529*f) : False := fails (both056 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both12 (F1 : 0 < 100*b+100*c-129*f) (F2 : 0 < 100*a+100*b-400*c+100*d+100*e-29*f) : False := fails (both126 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both13 (F1 : 0 < 100*b+100*d-129*f) (F2 : 0 < 100*a+100*b+100*c-400*d+100*e-29*f) : False := fails (both136 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both14 (F1 : 0 < 100*b+100*e-129*f) (F2 : 0 < 100*a+100*b+100*c+100*d-400*e-29*f) : False := fails (both146 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both15 (F1 : 0 < 100*b-29*f) (F2 : 0 < 100*a+100*b+100*c+100*d+100*e-529*f) : False := fails (both156 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both23 (F1 : 0 < 100*c+100*d-129*f) (F2 : 0 < 100*a+100*b+100*c-400*d+100*e-29*f) : False := fails (both236 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both24 (F1 : 0 < 100*c+100*e-129*f) (F2 : 0 < 100*a+100*b+100*c+100*d-400*e-29*f) : False := fails (both246 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both25 (F1 : 0 < 100*c-29*f) (F2 : 0 < 100*a+100*b+100*c+100*d+100*e-529*f) : False := fails (both256 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both34 (F1 : 0 < 100*d+100*e-129*f) (F2 : 0 < 100*a+100*b+100*c+100*d-400*e-29*f) : False := fails (both346 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both35 (F1 : 0 < 100*d-29*f) (F2 : 0 < 100*a+100*b+100*c+100*d+100*e-529*f) : False := fails (both356 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have no_both45 (F1 : 0 < 100*e-29*f) (F2 : 0 < 100*a+100*b+100*c+100*d+100*e-529*f) : False := fails (both456 a b c d e f nonneg oa ob oc od oe floor hwide F1 F2)
    have minV : 5 * v0 + X ≤ a+b+c+d+e+f := by
      clear squares allCS fails loCS hiCS sumP pSum limits wide hwide; omega
    clear total squares allCS fails loCS hiCS sumP limits floor wide hwide heavy before maxX minX ov0 ov1 ov2 ov3 ov4 v1 v2 v3 v4
    have three_nz (i j k : Fin 6) (hsum : (p i : Int) + (p j : Int) + (p k : Int) ≤ X) (hi : p i ≠ 0) (hj : p j ≠ 0) (hk : p k ≠ 0) : False := by
      have h1 := pnz i hi; have h2 := pnz j hj; have h3 := pnz k hk
      have h4 : 2 * X ≤ 3 * v0 := by omega
      exact no_many () (by omega)
    have le_one (i : Fin 6) (h : X ≤ (p i : Int)) : False := by
      have := py i; have := capY i; dsimp only [X, f] at *; omega
    by_cases zero0 : p 0 = 0
    · by_cases zero1 : p 1 = 0
      · by_cases zero2 : p 2 = 0
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · omega
              · exact le_one 5 (by omega)
            · by_cases zero5 : p 5 = 0
              · exact le_one 4 (by omega)
              · by_cases si : (p 4 : Int) ≤ a
                · by_cases sj : (p 5 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 5 sj; have hv := pv 5; change (p 5 : Int) = f at hj
                    exact no_one5 (by omega) (by omega)
                · by_cases sj : (p 5 : Int) ≤ a
                  · have hi := pfull 4 si; have hv := pv 4; change (p 4 : Int) = e at hi
                    exact no_one4 (by omega) (by omega)
                  · have hi := pfull 4 si; have hj := pfull 5 sj; have hv := pv 5
                    change (p 4 : Int) = e at hi; change (p 5 : Int) = f at hj
                    exact no_both45 (by omega) (by omega)
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · exact le_one 3 (by omega)
              · by_cases si : (p 3 : Int) ≤ a
                · by_cases sj : (p 5 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 5 sj; have hv := pv 5; change (p 5 : Int) = f at hj
                    exact no_one5 (by omega) (by omega)
                · by_cases sj : (p 5 : Int) ≤ a
                  · have hi := pfull 3 si; have hv := pv 3; change (p 3 : Int) = d at hi
                    exact no_one3 (by omega) (by omega)
                  · have hi := pfull 3 si; have hj := pfull 5 sj; have hv := pv 5
                    change (p 3 : Int) = d at hi; change (p 5 : Int) = f at hj
                    exact no_both35 (by omega) (by omega)
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 3 : Int) ≤ a
                · by_cases sj : (p 4 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 4 sj; have hv := pv 4; change (p 4 : Int) = e at hj
                    exact no_one4 (by omega) (by omega)
                · by_cases sj : (p 4 : Int) ≤ a
                  · have hi := pfull 3 si; have hv := pv 3; change (p 3 : Int) = d at hi
                    exact no_one3 (by omega) (by omega)
                  · have hi := pfull 3 si; have hj := pfull 4 sj; have hv := pv 4
                    change (p 3 : Int) = d at hi; change (p 4 : Int) = e at hj
                    exact no_both34 (by omega) (by omega)
              · exact three_nz 3 4 5 (by omega) zero3 zero4 zero5
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · exact le_one 2 (by omega)
              · by_cases si : (p 2 : Int) ≤ a
                · by_cases sj : (p 5 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 5 sj; have hv := pv 5; change (p 5 : Int) = f at hj
                    exact no_one5 (by omega) (by omega)
                · by_cases sj : (p 5 : Int) ≤ a
                  · have hi := pfull 2 si; have hv := pv 2; change (p 2 : Int) = c at hi
                    exact no_one2 (by omega) (by omega)
                  · have hi := pfull 2 si; have hj := pfull 5 sj; have hv := pv 5
                    change (p 2 : Int) = c at hi; change (p 5 : Int) = f at hj
                    exact no_both25 (by omega) (by omega)
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 2 : Int) ≤ a
                · by_cases sj : (p 4 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 4 sj; have hv := pv 4; change (p 4 : Int) = e at hj
                    exact no_one4 (by omega) (by omega)
                · by_cases sj : (p 4 : Int) ≤ a
                  · have hi := pfull 2 si; have hv := pv 2; change (p 2 : Int) = c at hi
                    exact no_one2 (by omega) (by omega)
                  · have hi := pfull 2 si; have hj := pfull 4 sj; have hv := pv 4
                    change (p 2 : Int) = c at hi; change (p 4 : Int) = e at hj
                    exact no_both24 (by omega) (by omega)
              · exact three_nz 2 4 5 (by omega) zero2 zero4 zero5
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 2 : Int) ≤ a
                · by_cases sj : (p 3 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 3 sj; have hv := pv 3; change (p 3 : Int) = d at hj
                    exact no_one3 (by omega) (by omega)
                · by_cases sj : (p 3 : Int) ≤ a
                  · have hi := pfull 2 si; have hv := pv 2; change (p 2 : Int) = c at hi
                    exact no_one2 (by omega) (by omega)
                  · have hi := pfull 2 si; have hj := pfull 3 sj; have hv := pv 3
                    change (p 2 : Int) = c at hi; change (p 3 : Int) = d at hj
                    exact no_both23 (by omega) (by omega)
              · exact three_nz 2 3 5 (by omega) zero2 zero3 zero5
            · exact three_nz 2 3 4 (by omega) zero2 zero3 zero4
      · by_cases zero2 : p 2 = 0
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · exact le_one 1 (by omega)
              · by_cases si : (p 1 : Int) ≤ a
                · by_cases sj : (p 5 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 5 sj; have hv := pv 5; change (p 5 : Int) = f at hj
                    exact no_one5 (by omega) (by omega)
                · by_cases sj : (p 5 : Int) ≤ a
                  · have hi := pfull 1 si; have hv := pv 1; change (p 1 : Int) = b at hi
                    exact no_one1 (by omega) (by omega)
                  · have hi := pfull 1 si; have hj := pfull 5 sj; have hv := pv 5
                    change (p 1 : Int) = b at hi; change (p 5 : Int) = f at hj
                    exact no_both15 (by omega) (by omega)
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 1 : Int) ≤ a
                · by_cases sj : (p 4 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 4 sj; have hv := pv 4; change (p 4 : Int) = e at hj
                    exact no_one4 (by omega) (by omega)
                · by_cases sj : (p 4 : Int) ≤ a
                  · have hi := pfull 1 si; have hv := pv 1; change (p 1 : Int) = b at hi
                    exact no_one1 (by omega) (by omega)
                  · have hi := pfull 1 si; have hj := pfull 4 sj; have hv := pv 4
                    change (p 1 : Int) = b at hi; change (p 4 : Int) = e at hj
                    exact no_both14 (by omega) (by omega)
              · exact three_nz 1 4 5 (by omega) zero1 zero4 zero5
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 1 : Int) ≤ a
                · by_cases sj : (p 3 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 3 sj; have hv := pv 3; change (p 3 : Int) = d at hj
                    exact no_one3 (by omega) (by omega)
                · by_cases sj : (p 3 : Int) ≤ a
                  · have hi := pfull 1 si; have hv := pv 1; change (p 1 : Int) = b at hi
                    exact no_one1 (by omega) (by omega)
                  · have hi := pfull 1 si; have hj := pfull 3 sj; have hv := pv 3
                    change (p 1 : Int) = b at hi; change (p 3 : Int) = d at hj
                    exact no_both13 (by omega) (by omega)
              · exact three_nz 1 3 5 (by omega) zero1 zero3 zero5
            · exact three_nz 1 3 4 (by omega) zero1 zero3 zero4
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 1 : Int) ≤ a
                · by_cases sj : (p 2 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 2 sj; have hv := pv 2; change (p 2 : Int) = c at hj
                    exact no_one2 (by omega) (by omega)
                · by_cases sj : (p 2 : Int) ≤ a
                  · have hi := pfull 1 si; have hv := pv 1; change (p 1 : Int) = b at hi
                    exact no_one1 (by omega) (by omega)
                  · have hi := pfull 1 si; have hj := pfull 2 sj; have hv := pv 2
                    change (p 1 : Int) = b at hi; change (p 2 : Int) = c at hj
                    exact no_both12 (by omega) (by omega)
              · exact three_nz 1 2 5 (by omega) zero1 zero2 zero5
            · exact three_nz 1 2 4 (by omega) zero1 zero2 zero4
          · exact three_nz 1 2 3 (by omega) zero1 zero2 zero3
    · by_cases zero1 : p 1 = 0
      · by_cases zero2 : p 2 = 0
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · exact le_one 0 (by omega)
              · by_cases si : (p 0 : Int) ≤ a
                · by_cases sj : (p 5 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 5 sj; have hv := pv 5; change (p 5 : Int) = f at hj
                    exact no_one5 (by omega) (by omega)
                · by_cases sj : (p 5 : Int) ≤ a
                  · have hi := pfull 0 si; have hv := pv 0; change (p 0 : Int) = a at hi
                    exact no_one0 (by omega) (by omega)
                  · have hi := pfull 0 si; have hj := pfull 5 sj; have hv := pv 5
                    change (p 0 : Int) = a at hi; change (p 5 : Int) = f at hj
                    exact no_both05 (by omega) (by omega)
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 0 : Int) ≤ a
                · by_cases sj : (p 4 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 4 sj; have hv := pv 4; change (p 4 : Int) = e at hj
                    exact no_one4 (by omega) (by omega)
                · by_cases sj : (p 4 : Int) ≤ a
                  · have hi := pfull 0 si; have hv := pv 0; change (p 0 : Int) = a at hi
                    exact no_one0 (by omega) (by omega)
                  · have hi := pfull 0 si; have hj := pfull 4 sj; have hv := pv 4
                    change (p 0 : Int) = a at hi; change (p 4 : Int) = e at hj
                    exact no_both04 (by omega) (by omega)
              · exact three_nz 0 4 5 (by omega) zero0 zero4 zero5
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 0 : Int) ≤ a
                · by_cases sj : (p 3 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 3 sj; have hv := pv 3; change (p 3 : Int) = d at hj
                    exact no_one3 (by omega) (by omega)
                · by_cases sj : (p 3 : Int) ≤ a
                  · have hi := pfull 0 si; have hv := pv 0; change (p 0 : Int) = a at hi
                    exact no_one0 (by omega) (by omega)
                  · have hi := pfull 0 si; have hj := pfull 3 sj; have hv := pv 3
                    change (p 0 : Int) = a at hi; change (p 3 : Int) = d at hj
                    exact no_both03 (by omega) (by omega)
              · exact three_nz 0 3 5 (by omega) zero0 zero3 zero5
            · exact three_nz 0 3 4 (by omega) zero0 zero3 zero4
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 0 : Int) ≤ a
                · by_cases sj : (p 2 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 2 sj; have hv := pv 2; change (p 2 : Int) = c at hj
                    exact no_one2 (by omega) (by omega)
                · by_cases sj : (p 2 : Int) ≤ a
                  · have hi := pfull 0 si; have hv := pv 0; change (p 0 : Int) = a at hi
                    exact no_one0 (by omega) (by omega)
                  · have hi := pfull 0 si; have hj := pfull 2 sj; have hv := pv 2
                    change (p 0 : Int) = a at hi; change (p 2 : Int) = c at hj
                    exact no_both02 (by omega) (by omega)
              · exact three_nz 0 2 5 (by omega) zero0 zero2 zero5
            · exact three_nz 0 2 4 (by omega) zero0 zero2 zero4
          · exact three_nz 0 2 3 (by omega) zero0 zero2 zero3
      · by_cases zero2 : p 2 = 0
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · by_cases zero5 : p 5 = 0
              · by_cases si : (p 0 : Int) ≤ a
                · by_cases sj : (p 1 : Int) ≤ a
                  · exact no_small () (by omega)
                  · have hj := pfull 1 sj; have hv := pv 1; change (p 1 : Int) = b at hj
                    exact no_one1 (by omega) (by omega)
                · by_cases sj : (p 1 : Int) ≤ a
                  · have hi := pfull 0 si; have hv := pv 0; change (p 0 : Int) = a at hi
                    exact no_one0 (by omega) (by omega)
                  · have hi := pfull 0 si; have hj := pfull 1 sj; have hv := pv 1
                    change (p 0 : Int) = a at hi; change (p 1 : Int) = b at hj
                    exact no_both01 (by omega) (by omega)
              · exact three_nz 0 1 5 (by omega) zero0 zero1 zero5
            · exact three_nz 0 1 4 (by omega) zero0 zero1 zero4
          · exact three_nz 0 1 3 (by omega) zero0 zero1 zero3
        · exact three_nz 0 1 2 (by omega) zero0 zero1 zero2

end L2.W5
