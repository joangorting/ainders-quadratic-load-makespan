import L2Cauchy
import L2Core
import L2CertM4

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

namespace L2.W5

theorem sorted4 (x y : Fin 4 → Nat)
    (ordX : ∀ i j : Fin 4, i.val ≤ j.val → x i ≤ x j)
    (ordY : ∀ i j : Fin 4, i.val ≤ j.val → y i ≤ y j)
    (floorY : 174*y 3 ≤ 325*y 0)
    (mass : sumF 4 x = sumF 4 y)
    (ener : sumF 4 (fun j => x j*x j) ≤ sumF 4 (fun i => y i*y i))
    (t : BundleTable x y) : 25*x 3 ≤ 29*y 3 := by
  by_cases good : 25*x 3 ≤ 29*y 3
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
  have large : 29*d < 25*X := by dsimp [d,X]; omega
  have floor : 174*d ≤ 325*a := by dsimp [d,a]; omega
  have nonneg : 0 ≤ a := by dsimp [a]; omega
  have oa : a ≤ b := Int.ofNat_le.mpr (ordY 0 1 (by decide))
  have ov0 : v0 ≤ v1 := Int.ofNat_le.mpr (ordX 0 1 (by decide))
  have ob : b ≤ c := Int.ofNat_le.mpr (ordY 1 2 (by decide))
  have ov1 : v1 ≤ v2 := Int.ofNat_le.mpr (ordX 1 2 (by decide))
  have oc : c ≤ d := Int.ofNat_le.mpr (ordY 2 3 (by decide))
  have ov2 : v2 ≤ X := Int.ofNat_le.mpr (ordX 2 3 (by decide))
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
  have fails : ¬ (0 ≤ 3*(29*d)*(29*d)+(25*(a+b+c+d)-(29*d))*(25*(a+b+c+d)-(29*d))-1875*(a*a+b*b+c*c+d*d)) := by
    intro cert
    exact exclude_peak 3 25 (29*d) X (a+b+c+d) (a*a+b*b+c*c+d*d) (by decide) (by decide)
      large (by omega) allCS (by simpa using cert)
  have loCS : 2*(X*X+v0*v0)+((a+b+c+d)-X-v0)*((a+b+c+d)-X-v0) ≤ 2*(a*a+b*b+c*c+d*d) := by
    have H := Cauchy.cauchy [v1,v2] 2 (by decide) rfl
    have G : (v1+v2)*(v1+v2) ≤ 2*(v1*v1+v2*v2) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d)-X-v0 = v1+v2 := by omega
    rw [R]
    omega
  have hiCS : 2*(X*X+v2*v2)+((a+b+c+d)-X-v2)*((a+b+c+d)-X-v2) ≤ 2*(a*a+b*b+c*c+d*d) := by
    have H := Cauchy.cauchy [v0,v1] 2 (by decide) rfl
    have G : (v0+v1)*(v0+v1) ≤ 2*(v0*v0+v1*v1) := by
      simpa only [Cauchy.s1,Cauchy.s2,Cauchy.moment,Int.add_zero,Int.add_assoc] using H
    have R : (a+b+c+d)-X-v2 = v0+v1 := by omega
    rw [R]
    omega
  have heavy (i : Fin 4) (ni : i ≠ 0) : y 1 ≤ y i := by
    apply ordY
    have h : i.val ≠ 0 := fun h => ni (Fin.ext h)
    change 1 ≤ i.val
    omega
  have before (j : Fin 4) (nj : j ≠ 3) : x j ≤ x 2 := by
    apply ordX
    have h : j.val ≠ 3 := fun h => nj (Fin.ext h)
    have v := j.isLt
    change j.val ≤ 2
    omega
  have capY (i : Fin 4) : y i ≤ y 3 := ordY i 3 (by have := i.isLt; change _ ≤ 3; omega)
  have maxX (i : Fin 4) : x i ≤ x 3 := ordX i 3 (by have := i.isLt; change _ ≤ 3; omega)
  have minX (i : Fin 4) : x 0 ≤ x i := ordX 0 i (Nat.zero_le _)
  by_cases wide : 3*a < 2*b
  · have lowSide : a < v0 := by
      by_cases good : a < v0
      · exact good
      exfalso
      apply exclude_side 2 25 (29*d) (25*a) X v0 (a+b+c+d) (a*a+b*b+c*c+d*d) (by decide) (by decide) (by omega) loCS
      · have cert := hiLight4 a b c d nonneg oa ob oc floor (by omega)
        simpa using cert
      · omega
      · exact Or.inl ⟨by omega,by omega⟩
    have highSide : v2 < b := by
      by_cases good : v2 < b
      · exact good
      exfalso
      apply exclude_side 2 25 (29*d) (25*b) X v2 (a+b+c+d) (a*a+b*b+c*c+d*d) (by decide) (by decide) (by omega) hiCS
      · have cert := hiSecond4 a b c d nonneg oa ob oc floor (by omega)
        simpa using cert
      · omega
      · exact Or.inr ⟨by omega,by omega⟩
    apply W4.interleaving_impossible t.toOperational 0 3 (y 3) capY (by dsimp [X,d] at large; omega)
    · intro i ni
      have hh := heavy i ni
      dsimp [a,b,d] at wide
      have ceiling := capY 1
      omega
    · intro i j ni nj
      have hh := heavy i ni
      have jj := before j nj
      dsimp [v2,b] at highSide
      omega
    · intro j nj
      have h := minX j
      dsimp [a,v0] at lowSide
      omega
  · by_cases localGap : 3*d ≤ 10*(b-a)
    · have nearLow : 73*d < 100*v0 := by
        by_cases pass : 73*d < 100*v0
        · exact pass
        exfalso
        apply exclude_side 2 100 (116*d) (73*d) X v0 (a+b+c+d) (a*a+b*b+c*c+d*d) (by decide) (by decide) (by omega) loCS
        · have cert := nearLow4 a b c d nonneg oa ob oc floor (by omega) (by omega)
          simpa using cert
        · omega
        · exact Or.inl ⟨by omega,by omega⟩
      have nearHigh : 10*v2 < 9*d := by
        by_cases pass : 10*v2 < 9*d
        · exact pass
        exfalso
        apply exclude_side 2 50 (58*d) (45*d) X v2 (a+b+c+d) (a*a+b*b+c*c+d*d) (by decide) (by decide) (by omega) hiCS
        · have cert := nearHigh4 a b c d nonneg oa ob oc floor (by omega) (by omega)
          simpa using cert
        · omega
        · exact Or.inr ⟨by omega,by omega⟩
      have nearGap : 50*v2+50*a < 50*b+29*d := by
        by_cases pass : 50*v2+50*a < 50*b+29*d
        · exact pass
        exfalso
        apply exclude_side 2 50 (58*d) (-50*a+50*b+29*d) X v2 (a+b+c+d) (a*a+b*b+c*c+d*d) (by decide) (by decide) (by omega) hiCS
        · have cert := nearGap4 a b c d nonneg oa ob oc floor (by omega) (by omega)
          simpa using cert
        · omega
        · exact Or.inr ⟨by omega,by omega⟩
      apply near_collision x y t (y 3) capY heavy maxX minX
      · dsimp [d,X] at large; omega
      · dsimp [a,b,d] at *; omega
      · dsimp [a,b,d] at *; omega
      · dsimp [a,b] at wide; omega
      · dsimp [X,v0,v1,v2,a,b,c,d] at *; omega
      · intro j nj
        have lo := minX j
        have upper := before j nj
        dsimp [v0,v2,a,b,d] at nearLow nearHigh nearGap wide localGap oa ob oc
        omega
    · let p (i : Fin 4) : Nat := t.w i 3
      have limits (i : Fin 4) : (p i : Int) ≤ (y i : Int) ∧ (p i : Int) ≤ v0 ∧
          ((p i : Int)=0 ∨ X ≤ v0+(p i : Int)) ∧ ((p i : Int) ≤ a ∨ p i = y i) := by
        have row := Higher.sf_object (t.w i) 3
        rw [t.row] at row
        have hh := capY i
        have prop : t.w i 3 < x 3 := by dsimp [X,d] at large; omega
        have room := t.rest i 3 0 prop
        have cell := t.colPart i 3 0
        have rest := t.rowRest i 3 0
        refine ⟨Int.ofNat_le.mpr row, Int.ofNat_le.mpr room, ?_, ?_⟩
        · by_cases h : t.w i 3 = 0
          · exact Or.inl (by dsimp [p]; omega)
          · have := cell (Nat.pos_of_ne_zero h); exact Or.inr (by dsimp [p, v0, X]; omega)
        · by_cases h : t.w i 3 = y i
          · exact Or.inr h
          · have := rest (Nat.lt_of_le_of_ne row h); exact Or.inl (by dsimp [p, a]; omega)
      have sumP := t.col 3
      change p 0+(p 1+(p 2+(p 3+0))) = x 3 at sumP
      have pv (i : Fin 4) : (p i : Int) ≤ v0 := (limits i).2.1
      have py (i : Fin 4) : (p i : Int) ≤ (y i : Int) := (limits i).1
      have pnz (i : Fin 4) (h : p i ≠ 0) : X ≤ v0 + (p i : Int) := by rcases (limits i).2.2.1 with z | z <;> omega
      have pfull (i : Fin 4) (h : ¬ (p i : Int) ≤ a) : (p i : Int) = (y i : Int) := by rcases (limits i).2.2.2 with z | z <;> omega
      have pSum : (p 0 : Int)+(p 1 : Int)+(p 2 : Int)+(p 3 : Int) = X := by dsimp [X]; omega
      have no_many (_ : Unit) (F : 0 < 75*a+75*b+75*c-186*d) : False := fails (many4 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega))
      have no_small (_ : Unit) (F : 0 < 50*a-29*d) : False := fails (small4 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega))
      have no_one0 (F1 : 0 < 50*a-29*d) (F2 : 0 < -50*a+25*b+25*c-4*d) : False := fails (one04 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_one1 (F1 : 0 < 25*a+25*b-29*d) (F2 : 0 < 25*a-50*b+25*c-4*d) : False := fails (one14 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_one2 (F1 : 0 < 25*a+25*c-29*d) (F2 : 0 < 25*a+25*b-50*c-4*d) : False := fails (one24 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_one3 (F1 : 0 < 25*a-4*d) (F2 : 0 < 25*a+25*b+25*c-79*d) : False := fails (one34 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_both01 (F1 : 0 < 25*a+25*b-29*d) (F2 : 0 < 25*a-50*b+25*c-4*d) : False := fails (both014 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_both02 (F1 : 0 < 25*a+25*c-29*d) (F2 : 0 < 25*a+25*b-50*c-4*d) : False := fails (both024 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_both03 (F1 : 0 < 25*a-4*d) (F2 : 0 < 25*a+25*b+25*c-79*d) : False := fails (both034 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_both12 (F1 : 0 < 25*b+25*c-29*d) (F2 : 0 < 25*a+25*b-50*c-4*d) : False := fails (both124 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_both13 (F1 : 0 < 25*b-4*d) (F2 : 0 < 25*a+25*b+25*c-79*d) : False := fails (both134 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have no_both23 (F1 : 0 < 25*c-4*d) (F2 : 0 < 25*a+25*b+25*c-79*d) : False := fails (both234 a b c d nonneg oa ob oc floor (by omega) (by omega) (by omega) (by omega))
      have minV : 3 * v0 + X ≤ a+b+c+d := by
        clear mass ener work en squares allCS fails loCS hiCS sumP limits wide localGap; omega
      clear mass ener work en total squares allCS fails loCS hiCS sumP limits floor wide localGap heavy before maxX minX ov0 ov1 ov2 v1 v2
      have three_nz (i j k : Fin 4) (hsum : (p i : Int) + (p j : Int) + (p k : Int) ≤ X) (hi : p i ≠ 0) (hj : p j ≠ 0) (hk : p k ≠ 0) : False := by
        have h1 := pnz i hi; have h2 := pnz j hj; have h3 := pnz k hk
        have h4 : 2 * X ≤ 3 * v0 := by omega
        exact no_many () (by omega)
      have le_one (i : Fin 4) (h : X ≤ (p i : Int)) : False := by
        have := py i; have := capY i; dsimp only [X, d] at *; omega
      by_cases zero0 : p 0 = 0
      · by_cases zero1 : p 1 = 0
        · by_cases zero2 : p 2 = 0
          · by_cases zero3 : p 3 = 0
            · omega
            · exact le_one 3 (by omega)
          · by_cases zero3 : p 3 = 0
            · exact le_one 2 (by omega)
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
        · by_cases zero2 : p 2 = 0
          · by_cases zero3 : p 3 = 0
            · exact le_one 1 (by omega)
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
          · by_cases zero3 : p 3 = 0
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
            · exact three_nz 1 2 3 (by omega) zero1 zero2 zero3
      · by_cases zero1 : p 1 = 0
        · by_cases zero2 : p 2 = 0
          · by_cases zero3 : p 3 = 0
            · exact le_one 0 (by omega)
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
          · by_cases zero3 : p 3 = 0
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
            · exact three_nz 0 2 3 (by omega) zero0 zero2 zero3
        · by_cases zero2 : p 2 = 0
          · by_cases zero3 : p 3 = 0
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
            · exact three_nz 0 1 3 (by omega) zero0 zero1 zero3
          · exact three_nz 0 1 2 (by omega) zero0 zero1 zero2

end L2.W5
