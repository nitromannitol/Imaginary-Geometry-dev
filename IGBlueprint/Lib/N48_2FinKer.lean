import IGBlueprint.Lib.N36_2FinFieKer
import IGBlueprint.Lib.N32_3Fin

/-!
# Node 48.2: the kernel of the field given the rays at two points

`ker4`: the record `Q` determines the four rays from `z` and `v` and the differences of their indices (`rec4`). Given `Q` the field, on the sheet of the
first ray, is Gaussian on the complement of the rays, with a harmonic mean. `off4_eq`: this complement in terms of the sides of the contour.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N36_2Fin.Fie (ang)
open IGBlueprint.Lib.N31_7Fin (tr)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {z v : ℂ} {L R L' R' : PlaneField → Ray}

/-- The rays from `z` and `v` and the differences of their indices. -/
def rec4 (F : WPField (sd k).r → PlaneRay) (z v : ℂ) (L R L' R' : PlaneField → Ray) (h : PlaneField) :
    (PlaneRay × PlaneRay) × (PlaneRay × PlaneRay) × ℤ × ℤ × ℤ :=
  ((rays F (π / 2) h z, rays F (-π / 2) h z), (rays F (π / 2) h v, rays F (-π / 2) h v), (R h).groundIndex - (L h).groundIndex,
    (L' h).groundIndex - (L h).groundIndex, (R' h).groundIndex - (L h).groundIndex)

/-- The complement of the four rays. -/
def off4 (F : WPField (sd k).r → PlaneRay) (z v : ℂ) : PlaneField → Window := offs F (pts z ![v, v]) (ang ![π / 2, -π / 2])

/-- **The kernel for the rays from two points.** -/
theorem ker4 (hk : flowing k) (hF : PlaneVersion (sd k) F) (hL : Smp k z (π / 2) L) (hR : Smp k z (-π / 2) R)
    (hL' : Smp k v (π / 2) L') (hR' : Smp k v (-π / 2) R') :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (Q : PlaneField → Y) (M : PlaneField → PlaneField),
      Reads (plaw (sd k)) Q (rec4 F z v L R L' R') ∧ Ker (plaw (sd k)) Q (gfld k L) M (off4 F z v) ∧
        ∀ᵐ h ∂plaw (sd k), HarmonicDist (M h) (points (off4 F z v h)) := by
  have hP := isProb_plaw (good hk)
  obtain ⟨S₀, m₀, r₀, e₀⟩ := exists_version hk hF z (π / 2)
  obtain ⟨S₁, m₁, r₁, e₁⟩ := exists_version hk hF z (-π / 2)
  obtain ⟨S₂, m₂, r₂, e₂⟩ := exists_version hk hF v (π / 2)
  obtain ⟨S₃, m₃, r₃, e₃⟩ := exists_version hk hF v (-π / 2)
  let S : Fin (2 + 2) → PlaneField → Ray := Fin.cons S₀ (Fin.cons S₁ ![S₂, S₃])
  have H : Fam k F (pts z ![v, v]) (ang ![π / 2, -π / 2]) S := by
    refine ⟨hk, hF, Fin.cases m₀ (Fin.cases m₁ fun i => ?_), Fin.cases r₀ (Fin.cases r₁ fun i => ?_)⟩
    · fin_cases i
      · exact m₂
      · exact m₃
    · fin_cases i
      · exact r₂
      · exact r₃
  have eG : gfld k L =ᵐ[plaw (sd k)] gfld k (S 0) := by
    filter_upwards [e₀ L hL] with h h0
    unfold gfld; rw [h0]; rfl
  obtain ⟨M, hM, hH⟩ := H.ker
  refine ⟨Reports (2 + 2), inferInstance, (run k _ _ S).R, M, ⟨Fin (2 + 2) → RayStd, inferInstance, inferInstance, fun h => code ((run k _ _ S).R h),
    {h | Dat k F (pts z ![v, v]) (ang ![π / 2, -π / 2]) S h ∧ L h = S₀ h ∧ R h = S₁ h ∧ L' h = S₂ h ∧ R' h = S₃ h},
    ⟨H.rec_meas, code, measurable_code, ae_of_all _ fun _ => rfl⟩, ?_, ?_⟩, ?_, hH⟩
  · filter_upwards [H.dat, e₀ L hL, e₁ R hR, e₂ L' hL', e₃ R' hR'] with h h0 h1 h2 h3 h4 using ⟨h0, h1, h2, h3, h4⟩
  · rintro x ⟨hx, x0, x1, x2, x3⟩ y ⟨hy, y0, y1, y2, y3⟩ hxy
    have hs := det hx hy hxy
    have s0 := hs 0
    have s1 := hs 1
    have s2 := hs 2
    have s3 := hs 3
    unfold rec4
    rw [x0, x1, x2, x3, y0, y1, y2, y3]
    exact Prod.ext (Prod.ext s0.1 s1.1) (Prod.ext (Prod.ext s2.1 s3.1) (Prod.ext s1.2 (Prod.ext s2.2 s3.2)))
  · exact ⟨hM.mean, hM.dom, hM.adm, hM.law.1, hM.law.2.1, fun φ => (condExp_congr_ae (by
      filter_upwards [eG] with x hx
      rw [hx])).trans (hM.law.2.2 φ)⟩

/-- **The complement of the four rays**, by the sides of the contour at the two points. -/
theorem off4_eq {h : PlaneField} (g : Good k F z L R h) (g' : Good k F v L' R' h) : points (off4 F z v h) =
    (points ((ctr k h).openSide z .left) ∪ points ((ctr k h).openSide z .right)) ∩
      (points ((ctr k h).openSide v .left) ∪ points ((ctr k h).openSide v .right)) := by
  obtain ⟨d, hd⟩ := g.world.alt z Good.mem_z
  obtain ⟨d', hd'⟩ := g'.world.alt v Good.mem_z
  obtain ⟨a1, a2, -, a4, -⟩ := g.sides sideStep hd
  obtain ⟨b1, b2, -, b4, -⟩ := g'.sides sideStep hd'
  have e : points (off4 F z v h) = interior ((points ((ctr k h).openSide z .left) ∪ points ((ctr k h).openSide z .right)) ∩
      (points ((ctr k h).openSide v .left) ∪ points ((ctr k h).openSide v .right))) := by
    rw [a1, a2, b1, b2, a4, b4]
    show interior _ = interior _
    congr 1
    rw [← compl_union]
    congr 1
    ext p
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
    constructor
    · rintro (h | h | h | h | ⟨i, -⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact i.elim0
    · rintro ((h | h) | (h | h))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
  rw [e]
  exact ((((ctr k h).openSide z .left).isOpen.union ((ctr k h).openSide z .right).isOpen).inter
    (((ctr k h).openSide v .left).isOpen.union ((ctr k h).openSide v .right).isOpen)).interior_eq

end IGBlueprint.Lib.N48_2Fin
