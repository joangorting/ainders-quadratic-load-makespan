import L2Cauchy
import L2Core
import L2CertM5

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

namespace L2.W5

theorem sorted5 (x y : Fin 5 → Nat)
    (ordX : ∀ i j : Fin 5, i.val ≤ j.val → x i ≤ x j)
    (ordY : ∀ i j : Fin 5, i.val ≤ j.val → y i ≤ y j)
    (floorY : 495*y 4 ≤ 928*y 0)
    (mass : sumF 5 x = sumF 5 y)
    (ener : sumF 5 (fun j => x j*x j) ≤ sumF 5 (fun i => y i*y i))
    (t : BundleTable x y) : 80*x 4 ≤ 99*y 4 := by
  by_cases good : 80*x 4 ≤ 99*y 4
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
  have large : 99*e < 80*X := by dsimp [e,X]; omega
  have floor : 495*e ≤ 928*a := by dsimp [e,a]; omega
  have nonneg : 0 ≤ a := by dsimp [a]; omega
  have oa : a ≤ b := Int.ofNat_le.mpr (ordY 0 1 (by decide))
  have ov0 : v0 ≤ v1 := Int.ofNat_le.mpr (ordX 0 1 (by decide))
  have ob : b ≤ c := Int.ofNat_le.mpr (ordY 1 2 (by decide))
  have ov1 : v1 ≤ v2 := Int.ofNat_le.mpr (ordX 1 2 (by decide))
  have oc : c ≤ d := Int.ofNat_le.mpr (ordY 2 3 (by decide))
  have ov2 : v2 ≤ v3 := Int.ofNat_le.mpr (ordX 2 3 (by decide))
  have od : d ≤ e := Int.ofNat_le.mpr (ordY 3 4 (by decide))
  have ov3 : v3 ≤ X := Int.ofNat_le.mpr (ordX 3 4 (by decide))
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
  have fails : ¬ (0 ≤ 4*(99*e)*(99*e)+(80*(a+b+c+d+e)-(99*e))*(80*(a+b+c+d+e)-(99*e))-25600*(a*a+b*b+c*c+d*d+e*e)) := by
    intro cert
    exact exclude_peak 4 80 (99*e) X (a+b+c+d+e) (a*a+b*b+c*c+d*d+e*e) (by decide) (by decide)
      large (by omega) allCS (by simpa using cert)
  have loCS : 3*(X*X+v0*v0)+((a+b+c+d+e)-X-v0)*((a+b+c+d+e)-X-v0) ≤ 3*(a*a+b*b+c*c+d*d+e*e) := by
    have H := Cauchy.cauchy [v1,v2,v3] 3 (by decide) rfl
    have G : (v1+v2+v3)*(v1+v2+v3) ≤ 3*(v1*v1+v2*v2+v3*v3) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d+e)-X-v0 = v1+v2+v3 := by omega
    rw [R]
    omega
  have hiCS : 3*(X*X+v3*v3)+((a+b+c+d+e)-X-v3)*((a+b+c+d+e)-X-v3) ≤ 3*(a*a+b*b+c*c+d*d+e*e) := by
    have H := Cauchy.cauchy [v0,v1,v2] 3 (by decide) rfl
    have G : (v0+v1+v2)*(v0+v1+v2) ≤ 3*(v0*v0+v1*v1+v2*v2) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d+e)-X-v3 = v0+v1+v2 := by omega
    rw [R]
    omega
  have heavy (i : Fin 5) (ni : i ≠ 0) : y 1 ≤ y i := by
    apply ordY
    have h : i.val ≠ 0 := fun h => ni (Fin.ext h)
    change 1 ≤ i.val
    omega
  have before (j : Fin 5) (nj : j ≠ 4) : x j ≤ x 3 := by
    apply ordX
    have h : j.val ≠ 4 := fun h => nj (Fin.ext h)
    have v := j.isLt
    change j.val ≤ 3
    omega
  have capY (i : Fin 5) : y i ≤ y 4 := ordY i 4 (by have := i.isLt; change _ ≤ 4; omega)
  have maxX (i : Fin 5) : x i ≤ x 4 := ordX i 4 (by have := i.isLt; change _ ≤ 4; omega)
  have minX (i : Fin 5) : x 0 ≤ x i := ordX 0 i (Nat.zero_le _)
  by_cases wide : 3*a < 2*b
  · have lowSide : a < v0 := by
      by_cases good : a < v0
      · exact good
      exfalso
      apply exclude_side 3 80 (99*e) (80*a) X v0 (a+b+c+d+e) (a*a+b*b+c*c+d*d+e*e) (by decide) (by decide) (by omega) loCS
      · have cert := hiLight5 a b c d e nonneg oa ob oc od floor (by omega)
        simpa using cert
      · omega
      · exact Or.inl ⟨by omega,by omega⟩
    have highSide : v3 < b := by
      by_cases good : v3 < b
      · exact good
      exfalso
      apply exclude_side 3 80 (99*e) (80*b) X v3 (a+b+c+d+e) (a*a+b*b+c*c+d*d+e*e) (by decide) (by decide) (by omega) hiCS
      · have cert := hiSecond5 a b c d e nonneg oa ob oc od floor (by omega)
        simpa using cert
      · omega
      · exact Or.inr ⟨by omega,by omega⟩
    apply W4.interleaving_impossible t.toOperational 0 4 (y 4) capY (by dsimp [X,e] at large; omega)
    · intro i ni
      have hh := heavy i ni
      dsimp [a,b,e] at wide
      have ceiling := capY 1
      omega
    · intro i j ni nj
      have hh := heavy i ni
      have jj := before j nj
      dsimp [v3,b] at highSide
      omega
    · intro j nj
      have h := minX j
      dsimp [a,v0] at lowSide
      omega
  · let p (i : Fin 5) : Nat := t.w i 4
    have limits (i : Fin 5) : (p i : Int) ≤ (y i : Int) ∧ (p i : Int) ≤ v0 ∧
        ((p i : Int)=0 ∨ X ≤ v0+(p i : Int)) ∧ ((p i : Int) ≤ a ∨ p i = y i) := by
      have row := Higher.sf_object (t.w i) 4
      rw [t.row] at row
      have hh := capY i
      have prop : t.w i 4 < x 4 := by dsimp [X,e] at large; omega
      have room := t.rest i 4 0 prop
      have cell := t.colPart i 4 0
      have rest := t.rowRest i 4 0
      refine ⟨Int.ofNat_le.mpr row, Int.ofNat_le.mpr room, ?_, ?_⟩
      · by_cases h : t.w i 4 = 0
        · exact Or.inl (by dsimp [p]; omega)
        · have := cell (Nat.pos_of_ne_zero h); exact Or.inr (by dsimp [p, v0, X]; omega)
      · by_cases h : t.w i 4 = y i
        · exact Or.inr h
        · have := rest (Nat.lt_of_le_of_ne row h); exact Or.inl (by dsimp [p, a]; omega)
    have sumP := t.col 4
    change p 0+(p 1+(p 2+(p 3+(p 4+0)))) = x 4 at sumP
    have pv (i : Fin 5) : (p i : Int) ≤ v0 := (limits i).2.1
    have py (i : Fin 5) : (p i : Int) ≤ (y i : Int) := (limits i).1
    have pnz (i : Fin 5) (h : p i ≠ 0) : X ≤ v0 + (p i : Int) := by rcases (limits i).2.2.1 with z | z <;> omega
    have pfull (i : Fin 5) (h : ¬ (p i : Int) ≤ a) : (p i : Int) = (y i : Int) := by rcases (limits i).2.2.2 with z | z <;> omega
    have pSum : (p 0 : Int)+(p 1 : Int)+(p 2 : Int)+(p 3 : Int)+(p 4 : Int) = X := by dsimp [X]; omega
    have no_many (_ : Unit) (F : 0 < 240*a+240*b+240*c+240*d-849*e) : False := fails (many5 a b c d e nonneg oa ob oc od floor (by omega) (by omega))
    have no_small (_ : Unit) (F : 0 < 160*a-99*e) : False := fails (small5 a b c d e nonneg oa ob oc od floor (by omega) (by omega))
    have no_one0 (F1 : 0 < 160*a-99*e) (F2 : 0 < -240*a+80*b+80*c+80*d-19*e) : False := fails (one05 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_one1 (F1 : 0 < 80*a+80*b-99*e) (F2 : 0 < 80*a-240*b+80*c+80*d-19*e) : False := fails (one15 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_one2 (F1 : 0 < 80*a+80*c-99*e) (F2 : 0 < 80*a+80*b-240*c+80*d-19*e) : False := fails (one25 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_one3 (F1 : 0 < 80*a+80*d-99*e) (F2 : 0 < 80*a+80*b+80*c-240*d-19*e) : False := fails (one35 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_one4 (F1 : 0 < 80*a-19*e) (F2 : 0 < 80*a+80*b+80*c+80*d-339*e) : False := fails (one45 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both01 (F1 : 0 < 80*a+80*b-99*e) (F2 : 0 < 80*a-240*b+80*c+80*d-19*e) : False := fails (both015 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both02 (F1 : 0 < 80*a+80*c-99*e) (F2 : 0 < 80*a+80*b-240*c+80*d-19*e) : False := fails (both025 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both03 (F1 : 0 < 80*a+80*d-99*e) (F2 : 0 < 80*a+80*b+80*c-240*d-19*e) : False := fails (both035 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both04 (F1 : 0 < 80*a-19*e) (F2 : 0 < 80*a+80*b+80*c+80*d-339*e) : False := fails (both045 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both12 (F1 : 0 < 80*b+80*c-99*e) (F2 : 0 < 80*a+80*b-240*c+80*d-19*e) : False := fails (both125 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both13 (F1 : 0 < 80*b+80*d-99*e) (F2 : 0 < 80*a+80*b+80*c-240*d-19*e) : False := fails (both135 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both14 (F1 : 0 < 80*b-19*e) (F2 : 0 < 80*a+80*b+80*c+80*d-339*e) : False := fails (both145 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both23 (F1 : 0 < 80*c+80*d-99*e) (F2 : 0 < 80*a+80*b+80*c-240*d-19*e) : False := fails (both235 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both24 (F1 : 0 < 80*c-19*e) (F2 : 0 < 80*a+80*b+80*c+80*d-339*e) : False := fails (both245 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have no_both34 (F1 : 0 < 80*d-19*e) (F2 : 0 < 80*a+80*b+80*c+80*d-339*e) : False := fails (both345 a b c d e nonneg oa ob oc od floor (by omega) (by omega) (by omega))
    have minV : 4 * v0 + X ≤ a+b+c+d+e := by
      clear mass ener work en squares allCS fails loCS hiCS sumP limits wide; omega
    clear mass ener work en total squares allCS fails loCS hiCS sumP limits floor wide heavy before maxX minX ov0 ov1 ov2 ov3 v1 v2 v3
    have three_nz (i j k : Fin 5) (hsum : (p i : Int) + (p j : Int) + (p k : Int) ≤ X) (hi : p i ≠ 0) (hj : p j ≠ 0) (hk : p k ≠ 0) : False := by
      have h1 := pnz i hi; have h2 := pnz j hj; have h3 := pnz k hk
      have h4 : 2 * X ≤ 3 * v0 := by omega
      exact no_many () (by omega)
    have le_one (i : Fin 5) (h : X ≤ (p i : Int)) : False := by
      have := py i; have := capY i; dsimp only [X, e] at *; omega
    by_cases zero0 : p 0 = 0
    · by_cases zero1 : p 1 = 0
      · by_cases zero2 : p 2 = 0
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · omega
            · exact le_one 4 (by omega)
          · by_cases zero4 : p 4 = 0
            · exact le_one 3 (by omega)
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
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · exact le_one 2 (by omega)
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
          · by_cases zero4 : p 4 = 0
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
            · exact three_nz 2 3 4 (by omega) zero2 zero3 zero4
      · by_cases zero2 : p 2 = 0
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · exact le_one 1 (by omega)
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
          · by_cases zero4 : p 4 = 0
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
            · exact three_nz 1 3 4 (by omega) zero1 zero3 zero4
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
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
            · exact three_nz 1 2 4 (by omega) zero1 zero2 zero4
          · exact three_nz 1 2 3 (by omega) zero1 zero2 zero3
    · by_cases zero1 : p 1 = 0
      · by_cases zero2 : p 2 = 0
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
            · exact le_one 0 (by omega)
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
          · by_cases zero4 : p 4 = 0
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
            · exact three_nz 0 3 4 (by omega) zero0 zero3 zero4
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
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
            · exact three_nz 0 2 4 (by omega) zero0 zero2 zero4
          · exact three_nz 0 2 3 (by omega) zero0 zero2 zero3
      · by_cases zero2 : p 2 = 0
        · by_cases zero3 : p 3 = 0
          · by_cases zero4 : p 4 = 0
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
            · exact three_nz 0 1 4 (by omega) zero0 zero1 zero4
          · exact three_nz 0 1 3 (by omega) zero0 zero1 zero3
        · exact three_nz 0 1 2 (by omega) zero0 zero1 zero2

end L2.W5
