import IGBlueprint.Lib.N32_3FinKeKer

/-!
# Node 32.3: the step `KernelStep`

`kernelStep`: the marked kernel for the two rays from `z` and finitely many other rays. The observation is the record of the
run which completes the two rays and then the others. `recd_same`, `recd_det`: the grounded pair of rays
is determined by the record, and it determines the two rays and the difference of their integers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N30_2Rec (measurable_ofFn measurable_rayAddIndex)
open IGBlueprint.Lib.N22_1Fin (Good)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

section Code

variable {N : ℕ} [NeZero N] {u : Fin N → ℂ} {θ : Fin N → ℝ} {S : Fin N → PlaneField → Ray}

/-- A ray seen with the ground index of another one. -/
theorem Dat.comp {h : PlaneField} (hD : Dat k F u θ S h) (i : Fin N) (m : ℤ) :
    Ray.addIndex (S i h) m = ((ray F (θ i) (u i) h).addIndex (-(S i h).groundIndex + m)).sequence := by
  conv_lhs => rw [hD.seq i]
  exact seq_add _ _ _

theorem Dat.good {h : PlaneField} (hD : Dat k F u θ S h) (i : Fin N) (m : ℤ) (n : ℕ) : Ray.addIndex (S i h) m n ∈ Good := by
  rw [hD.comp]; exact good_seq (hD.nice i) _ n

/-- The rays and the differences of their integers determine the codes of the record. -/
theorem code_same {x y : PlaneField} (hx : Dat k F u θ S x) (hy : Dat k F u θ S y) (h : Same F u θ S x y) :
    code ((run k u θ S).R x) = code ((run k u θ S).R y) := by
  funext i
  rw [code_rec, code_rec, hx.comp, hy.comp, hx.ori, hy.ori, (h i).1, (h 0).1]
  have h1 := (h i).2
  have h2 : ∀ a b : ℤ, a = b → encR ((ray F (θ i) (u i) y).addIndex a).sequence =
      encR ((ray F (θ i) (u i) y).addIndex b).sequence := fun a b e => by rw [e]
  exact h2 _ _ (by omega)

/-- The record from its codes. -/
def ofCode (c : Fin N → RayStd) : Reports N := List.ofFn fun i => (i, .full, true, decR (c i))

omit [NeZero N] in
theorem measurable_ofCode : Measurable (ofCode (N := N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : ofCode (N := 0) = fun _ => [] := funext fun _ => rfl
    rw [this]; exact measurable_const
  have : NeZero N := ⟨hN.ne'⟩
  exact measurable_ofFn fun i => measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (measurable_decR.comp (measurable_pi_apply i))))

theorem ofCode_rec {h : PlaneField} (hD : Dat k F u θ S h) : ofCode (code ((run k u θ S).R h)) = (run k u θ S).R h := by
  rw [rec_eq h]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [← rec_eq h, code_rec, decR_encR (hD.good i _)]

end Code

/-! ### The two rays and the others -/

section Two

variable {n : ℕ} {z : ℂ} {w : Fin n → ℂ} {S : Fin (n + 2) → PlaneField → Ray}

/-- The starting points. -/
def pts (z : ℂ) (w : Fin n → ℂ) : Fin (n + 2) → ℂ := Fin.cons z (Fin.cons z w)

/-- The angles. -/
def angs (n : ℕ) : Fin (n + 2) → ℝ := Fin.cons (π / 2) (Fin.cons (-π / 2) fun _ => π / 2)

/-- The codes of the grounded pair. -/
def codeP (q : Ray × Ray) : RayStd × RayStd := (encR q.1, encR q.2)
def decP (s : RayStd × RayStd) : Ray × Ray := (decR s.1, decR s.2)

theorem measurable_codeP : Measurable codeP := (measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)
theorem measurable_decP : Measurable decP := (measurable_decR.comp measurable_fst).prodMk (measurable_decR.comp measurable_snd)

theorem recd_aem (H : Fam k F (pts z w) (angs n) S) : AEMeasurable (recd (S 0) (S 1)) (plaw (sd k)) :=
  (measurable_rayAddIndex.comp_aemeasurable ((H.meas 0).aemeasurable.prodMk (H.ground_aem 0))).prodMk
    (measurable_rayAddIndex.comp_aemeasurable ((H.meas 1).aemeasurable.prodMk (H.ground_aem 0)))

theorem decP_recd {h : PlaneField} (hD : Dat k F (pts z w) (angs n) S h) :
    decP (codeP (recd (S 0) (S 1) h)) = recd (S 0) (S 1) h :=
  Prod.ext (decR_encR (hD.good 0 _)) (decR_encR (hD.good 1 _))

theorem recd_same {x y : PlaneField} (hx : Dat k F (pts z w) (angs n) S x) (hy : Dat k F (pts z w) (angs n) S y)
    (h : Same F (pts z w) (angs n) S x y) : recd (S 0) (S 1) x = recd (S 0) (S 1) y := by
  have key : ∀ i, Ray.addIndex (S i x) (S 0 x).groundIndex = Ray.addIndex (S i y) (S 0 y).groundIndex := fun i => by
    rw [hx.comp, hy.comp, (h i).1]
    have h1 := (h i).2
    have h2 : -(S i x).groundIndex + (S 0 x).groundIndex = -(S i y).groundIndex + (S 0 y).groundIndex := by omega
    rw [h2]
  exact Prod.ext (key 0) (key 1)

/-- The grounded pair determines the two rays and the difference of their integers. -/
theorem recd_det {x y : PlaneField} (hx : Dat k F (pts z w) (angs n) S x) (hy : Dat k F (pts z w) (angs n) S y)
    (h : codeP (recd (S 0) (S 1) x) = codeP (recd (S 0) (S 1) y)) :
    (ray F (π / 2) z x = ray F (π / 2) z y ∧ ray F (-π / 2) z x = ray F (-π / 2) z y) ∧
      (S 1 x).groundIndex - (S 0 x).groundIndex = (S 1 y).groundIndex - (S 0 y).groundIndex := by
  have h0 : recd (S 0) (S 1) x = recd (S 0) (S 1) y := by rw [← decP_recd hx, h, decP_recd hy]
  have key : ∀ i, Ray.addIndex (S i x) (S 0 x).groundIndex = Ray.addIndex (S i y) (S 0 y).groundIndex →
      ray F (angs n i) (pts z w i) x = ray F (angs n i) (pts z w i) y ∧
        -(S i x).groundIndex + (S 0 x).groundIndex = -(S i y).groundIndex + (S 0 y).groundIndex := fun i hi => by
    rw [hx.comp, hy.comp] at hi
    exact N29_9Fin.sequence_inj (hx.nice i) (hy.nice i) hi
  have k0 := key 0 (congrArg Prod.fst h0)
  have k1 := key 1 (congrArg Prod.snd h0)
  exact ⟨⟨k0.1, k1.1⟩, by have := k1.2; omega⟩

theorem offs_eq (h : PlaneField) :
    offs F (pts z w) (angs n) h = off (rays F (π / 2) h) (rays F (-π / 2) h) z w := by
  have h1 : ∀ A : Fin (n + 2) → Set ℂ, ⋃ i, A i = (A 0 ∪ A 1) ∪ ⋃ i : Fin n, A i.succ.succ := fun A => by
    ext y
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, or_assoc]
    rfl
  unfold offs
  rw [h1]
  rfl

end Two

/-- A sample of a ray is a measurable function of the field, up to a null set. -/
theorem exists_version (hk : flowing k) (hF : PlaneVersion (sd k) F) (z : ℂ) (θ : ℝ) :
    ∃ S : PlaneField → Ray, Measurable S ∧ RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id S ∧
      ∀ L, ordinarySample (plaw (sd k)) (.plane (period k)) k z θ id L → L =ᵐ[plaw (sd k)] S := by
  obtain ⟨S, h1, h2, h3⟩ := exists_sample (good hk) hF z θ
  refine ⟨S, h1, h2, fun L hL => ?_⟩
  have h4 := hL.2.2
  rw [show period k = (sd k).r from (sd_r hk).symm] at h4
  exact sample_eq hF h3 (P := plaw (sd k)) ⟨aemeasurable_id, Measure.map_id⟩ h4

/-- **The step `KernelStep`.** -/
theorem kernelStep : KernelStep := by
  intro k hk F hF z L R hL hR
  have hP := isProb_plaw (good hk)
  obtain ⟨S₀, m₀, r₀, e₀⟩ := exists_version hk hF z (π / 2)
  obtain ⟨S₁, m₁, r₁, e₁⟩ := exists_version hk hF z (-π / 2)
  have e₀ := e₀ L hL
  have e₁ := e₁ R hR
  -- the family with the other rays
  have fam : ∀ (n : ℕ) (w : Fin n → ℂ), ∃ S : Fin (n + 2) → PlaneField → Ray, S 0 = S₀ ∧ S 1 = S₁ ∧
      Fam k F (pts z w) (angs n) S := fun n w => by
    choose T mT rT _ using fun i => exists_version hk hF (w i) (π / 2)
    refine ⟨Fin.cons S₀ (Fin.cons S₁ T), rfl, rfl, hk, hF, ?_, ?_⟩
    · exact Fin.cases m₀ (Fin.cases m₁ mT)
    · exact Fin.cases r₀ (Fin.cases r₁ rT)
  have eR : recd L R =ᵐ[plaw (sd k)] recd S₀ S₁ := by
    filter_upwards [e₀, e₁] with h h0 h1
    unfold recd; rw [h0, h1]
  have eG : gfld k L =ᵐ[plaw (sd k)] gfld k S₀ := by
    filter_upwards [e₀] with h h0
    unfold gfld; rw [h0]
  refine ⟨?_, ?_, fun n w => ?_⟩
  · obtain ⟨S, rfl, -, H⟩ := fam 0 Fin.elim0
    exact H.gfld_aem.congr eG.symm
  · obtain ⟨S, rfl, rfl, H⟩ := fam 0 Fin.elim0
    refine ⟨RayStd × RayStd, inferInstance, inferInstance, fun h => codeP (recd L R h),
      {h | Dat k F (pts z Fin.elim0) (angs 0) S h ∧ recd L R h = recd (S 0) (S 1) h},
      ⟨(recd_aem H).congr eR.symm, codeP, measurable_codeP, ae_of_all _ fun _ => rfl⟩, H.dat.and eR, ?_⟩
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy
    simp only [hx', hy'] at hxy
    exact Prod.ext (recd_det hx hy hxy).1.1 (recd_det hx hy hxy).1.2
  · obtain ⟨S, rfl, rfl, H⟩ := fam n w
    obtain ⟨M, hM, hMh⟩ := H.ker
    have hoff : (fun h => off (rays F (π / 2) h) (rays F (-π / 2) h) z w) = offs F (pts z w) (angs n) :=
      funext fun h => (offs_eq h).symm
    refine ⟨Reports (n + 2), inferInstance, (run k (pts z w) (angs n) S).R, M, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := H.read measurable_codeP measurable_decP (recd_aem H) (H.dat.mono fun x hx => decP_recd hx)
        fun x y hx hy h => recd_same hx hy h
      exact recovers_ae h1 (EventuallyEq.refl _ _) eR.symm
    · rintro rfl
      obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (std_law k) (measurable_codeP.comp_aemeasurable (recd_aem H)) H.rec_meas
        measurable_code measurable_ofCode (H.dat.mono fun x hx => ofCode_rec hx) H.dat fun x hx y hy hxy => by
          have h1 := recd_det hx hy hxy
          have h2 : Same F (pts z w) (angs 0) S x y :=
            Fin.cases ⟨h1.1.1, by omega⟩ (Fin.cases ⟨h1.1.2, h1.2⟩ fun i => i.elim0)
          rw [← ofCode_rec hx, code_same hx hy h2, ofCode_rec hy]
      exact recovers_ae ⟨recd_aem H, g ∘ codeP, hg.comp measurable_codeP, hge.mono fun _ h => h.symm⟩ eR.symm
        (EventuallyEq.refl _ _)
    · obtain ⟨T, i₁, i₂, g, D, h1, h2, h3⟩ := H.reads
      exact ⟨T, i₁, i₂, g, D, h1, h2, fun x hx y hy hxy => funext fun i => congrFun (h3 x hx y hy hxy) i.succ.succ⟩
    · rw [hoff]
      exact ⟨hM.mean, hM.dom, hM.adm, hM.law.1, hM.law.2.1, fun φ => (condExp_congr_ae (by
        filter_upwards [eG] with x hx
        rw [hx])).trans (hM.law.2.2 φ)⟩
    · filter_upwards [hMh] with h h1
      rw [← offs_eq]; exact h1

end IGBlueprint.Lib.N32_3Fin
