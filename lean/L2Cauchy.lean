import Init

namespace L2.Cauchy

def moment (f : Int → Int) : List Int → Int
  | [] => 0
  | z::zs => f z + moment f zs
abbrev s1 := moment (fun z => z)
abbrev s2 := moment (fun z => z*z)

theorem sq0 (z : Int) : 0 ≤ z*z := by
  have h := Int.sq_nonneg z
  rw [Int.pow_succ, Int.pow_one] at h
  exact h

theorem center (zs : List Int) (n b : Int) :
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

theorem cauchy (zs : List Int) (n : Int) (hn : 0 < n) (len : (zs.length : Int) = n) :
    s1 zs*s1 zs ≤ n*s2 zs := by
  by_cases ok : s1 zs*s1 zs ≤ n*s2 zs
  · exact ok
  · have h := center zs n (s1 zs)
    rw [len] at h
    have g := Int.mul_pos hn (show 0 < s1 zs*s1 zs-n*s2 zs by omega)
    have e : n*(s1 zs*s1 zs-n*s2 zs) = -(n*n*s2 zs-2*n*s1 zs*s1 zs+n*s1 zs*s1 zs) := by grind only
    omega

end L2.Cauchy
