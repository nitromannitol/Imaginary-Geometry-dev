import IGBlueprint.Lib.N28_2ContactDefs
import IGBlueprint.Lib.N28_1_NextExterior

/-! Node 28.2, `contact_exterior`, lemma 1 of the push of a cap: at every contact of the
strand with the loop after its closing time, the part of the strand between the old point and
the new one is again a simple loop, and it bounds the exterior at the new time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N30_1RayLoops
open InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

/-- The exterior after a simple loop which starts on an earlier closed loop `η[u,t]` and ends
after the time `t`. The old inside is contained in the new one. -/
theorem loop_after {e : PlaneRay} (hg : e.generated) (hlift : ∀ T, e.simpleLiftTo T)
    {u t o v : ℝ} (hc : e.closes u t) (ho : o ∈ Ico u t) (hv : t ≤ v)
    (he : e.η o = e.η v) (hinj : InjOn e.η (Ico o v)) :
    e.closes o v ∧ jordanIn (e.η '' Icc u t) ⊆ jordanIn (e.η '' Icc o v) := by
  obtain ⟨hut, hut', hIt, h0J, h0out, hdom⟩ := hc
  have hov : o < v := ho.2.trans_le hv
  have hcont := N24_5Ray.continuous_eta hg
  set J := e.η '' Icc u t with hJdef
  set C := e.η '' Icc o v with hCdef
  have hJ : IsJordanCurve J := isJordanCurve_image_loop hut hcont.continuousOn hIt hut'
  have hC : IsJordanCurve C := isJordanCurve_image_loop hov hcont.continuousOn hinj he
  have hzero : ∀ {K : Set ℂ}, IsJordanCurve K → 0 ∉ K → pt 0 ∉ unboundedComp K →
      (0 : ℂ) ∈ jordanIn K := fun hK h0 h1 =>
    InteractingSLE.Foundations.ThetaCurve.mem_jordanIn_of_not_mem_jordanOut h0
      fun h => h1 (pt_mem_unboundedComp_of_jordanOut hK h)
  obtain ⟨l, hlc, hli, hle⟩ := hlift v
  have hsub : Icc o v ⊆ Iic v := Icc_subset_Iic_self
  have h0C := N28_1Encloses.repeated_lift_encloses (l := l) hov hcont.continuousOn
    (hlc.mono hsub) (fun s hs => hle s hs.2)
    (fun h => hov.ne (hli (hsub ⟨le_rfl, hov.le⟩) (hsub ⟨hov.le, le_rfl⟩) h)) he
  have hOldC : Disjoint (jordanIn J) C := by
    refine Set.disjoint_left.2 ?_
    rintro _ hz ⟨r, hr, rfl⟩
    rcases le_total r t with h | h
    · exact hz.1 ⟨r, ⟨ho.1.trans hr.1, h⟩, rfl⟩
    · exact N28_1NextExterior.future_avoids_old_inside hg h hJ hdom hz
  have hNest : jordanIn J ⊆ jordanIn C :=
    IsPreconnected.subset_jordanIn hC (isPreconnected_jordanIn hJ) hOldC
      ⟨0, hzero hJ h0J h0out, hzero hC h0C.1 h0C.2⟩
  have hOld : e.trace t ⊆ closure (jordanIn J) := by
    intro z hz
    rw [closure_jordanIn hJ]
    by_cases h : z ∈ J
    · exact Or.inr h
    · refine Or.inl (InteractingSLE.Foundations.ThetaCurve.mem_jordanIn_of_not_mem_jordanOut h ?_)
      intro hout
      have hd := pt_mem_unboundedComp_of_jordanOut hJ hout
      rw [← hdom] at hd
      exact N21_3.unboundedComp_subset (e.trace t) hd (mem_image_of_mem pt hz)
  have hOld' : e.trace t ⊆ closure (jordanIn C) := hOld.trans (closure_mono hNest)
  have hTrace : e.trace v ⊆ closure (jordanIn C) := by
    rintro _ (rfl | ⟨r, hr, rfl⟩)
    · exact hOld' (mem_insert _ _)
    · rcases le_total r t with h | h
      · exact hOld' (Or.inr ⟨r, h, rfl⟩)
      · exact mem_closure_jordanIn hC ⟨r, ⟨ho.2.le.trans h, hr⟩, rfl⟩
  refine ⟨⟨hov, he, hinj, h0C.1, h0C.2, ?_⟩, hNest⟩
  refine subset_antisymm (N21_3.unboundedComp_anti ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact Or.inr ⟨r, hr.2, rfl⟩
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (N21_3.pole_mem_unboundedComp C)
    intro z hz hzT
    exact Set.disjoint_left.1 (N28_1NextExterior.exterior_avoids_inside_closure hC) hz
      (image_mono hTrace hzT)

/-- Lemma 1 on one ray. -/
theorem contact_exterior_of {e : PlaneRay} (hg : e.generated) (hlift : ∀ T, e.simpleLiftTo T)
    {c u d t S : ℝ} (hB : Before e c u t) (hud : u < d) (hdt : d < t)
    (hS : InjOn e.η (Icc t S))
    (hret : ∀ v ∈ Ioc t S, e.η v ∈ e.η '' Icc u t → e.η v ∈ e.η '' Ioo u d)
    {j o : ℝ} (hj : j ∈ Icc t S) (ho : o ∈ Ico u d) (he : e.η j = e.η o) :
    e.closes o j := by
  obtain ⟨hcu, hcl, hI⟩ := hB
  have hut : u < t := hcl.1
  have hcont := N24_5Ray.continuous_eta hg
  have past : ∀ {a b : ℝ}, c ≤ a → a < t → c ≤ b → b < t → e.η a = e.η b → a = b :=
    fun ha ha' hb hb' h => hI ⟨ha, ha'⟩ ⟨hb, hb'⟩ h
  have fut : ∀ {a b : ℝ}, t ≤ a → a ≤ S → t ≤ b → b ≤ S → e.η a = e.η b → a = b :=
    fun ha ha' hb hb' h => hS ⟨ha, ha'⟩ ⟨hb, hb'⟩ h
  have htS : t ≤ S := hj.1.trans hj.2
  -- a contact whose old point is the base of the loop is the base itself
  have base : ∀ {r v : ℝ}, r = u → t ≤ v → v ≤ S → e.η v = e.η r → v = t := by
    intro r v hr hv hv' h
    exact fut hv hv' le_rfl htS (by rw [h, hr]; exact hcl.2.1)
  -- the loop is simple if no earlier contact has a later old point
  have simple : ∀ {o j : ℝ}, o ∈ Ico u d → j ∈ Icc t S → e.η j = e.η o →
      (∀ r ∈ Ico o d, ∀ v ∈ Ioo t j, e.η r ≠ e.η v) → InjOn e.η (Ico o j) := by
    intro o j ho hj he free
    have key : ∀ r1 ∈ Ico o j, ∀ r2 ∈ Ico o j, r1 < r2 → e.η r1 ≠ e.η r2 := by
      intro r1 h1 r2 h2 h12 h
      have hco : c ≤ r1 := hcu.le.trans (ho.1.trans h1.1)
      rcases lt_or_ge r2 t with h2t | h2t
      · exact h12.ne (past hco (h12.trans h2t) (hco.trans h12.le) h2t h)
      rcases lt_or_ge r1 t with h1t | h1t
      swap
      · exact h12.ne (fut h1t (h1.2.le.trans hj.2) h2t (h2.2.le.trans hj.2) h)
      rcases h2t.eq_or_lt with h2e | h2l
      · have hr1 : r1 = u := past hco h1t hcu.le hut (by rw [h, ← h2e]; exact hcl.2.1.symm)
        have hou : o = u := le_antisymm (h1.1.trans hr1.le) ho.1
        have hjt := base hou hj.1 hj.2 he
        exact absurd (h2.2.trans_le hjt.le) (not_lt.2 h2t)
      · have hmem : e.η r2 ∈ e.η '' Icc u t :=
          ⟨r1, ⟨ho.1.trans h1.1, h1t.le⟩, h⟩
        obtain ⟨r, hr, hre⟩ := hret r2 ⟨h2l, h2.2.le.trans hj.2⟩ hmem
        have hrr : r1 = r :=
          past hco h1t (hcu.le.trans hr.1.le) (hr.2.trans hdt) (h.trans hre.symm)
        exact free r1 ⟨h1.1, hrr.le.trans_lt hr.2⟩ r2 ⟨h2l, h2.2⟩ h
    intro a ha b hb h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (key a ha b hb hab)
    · exact hab
    · exact absurd h.symm (key b hb a ha hab)
  have after : ∀ {o j : ℝ}, o ∈ Ico u d → j ∈ Icc t S → e.η j = e.η o →
      InjOn e.η (Ico o j) →
      e.closes o j ∧ jordanIn (e.η '' Icc u t) ⊆ jordanIn (e.η '' Icc o j) :=
    fun ho hj he hi => loop_after hg hlift hcl ⟨ho.1, ho.2.trans hdt⟩ hj.1 he.symm hi
  refine (after ho hj he (simple ho hj he ?_)).1
  -- there is no earlier contact with a later old point
  intro r hr v hv hrv
  have hro : o < r := by
    rcases hr.1.eq_or_lt with h | h
    swap; · exact h
    refine absurd (fut hv.1.le (hv.2.le.trans hj.2) hj.1 hj.2 ?_) hv.2.ne
    rw [← hrv, ← h, he]
  set Z : Set (ℝ × ℝ) := (Icc r d ×ˢ Icc t j) ∩ {q | e.η q.1 = e.η q.2} with hZ
  have hZc : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (hcont.comp continuous_fst) (hcont.comp continuous_snd))
  have hZne : Z.Nonempty := ⟨(r, v), ⟨⟨le_rfl, hr.2.le⟩, hv.1.le, hv.2.le⟩, hrv⟩
  obtain ⟨⟨o', v'⟩, ⟨⟨ho1, hv1⟩, heq⟩, hmax⟩ :=
    hZc.exists_isMaxOn hZne continuous_fst.continuousOn
  change e.η o' = e.η v' at heq
  have hoo' : o < o' := hro.trans_le ho1.1
  have hco' : c ≤ o' := hcu.le.trans (ho.1.trans hoo'.le)
  have ho't : o' < t := ho1.2.trans_lt hdt
  have hcoo : c ≤ o := hcu.le.trans ho.1
  have hot : o < t := ho.2.trans hdt
  have hv'j : v' < j := by
    refine lt_of_le_of_ne hv1.2 fun h => ?_
    exact hoo'.ne' (past hco' ho't hcoo hot (by rw [heq, h, he]))
  have htv' : t < v' := by
    refine lt_of_le_of_ne hv1.1 fun h => ?_
    have h1 : o' = u := past hco' ho't hcu.le hut (by rw [heq, ← h]; exact hcl.2.1.symm)
    exact absurd (ho.1.trans_lt hoo') (by rw [h1]; exact lt_irrefl _)
  have hv'S : v' ≤ S := hv1.2.trans hj.2
  have ho' : o' ∈ Ico u d := by
    have hmem : e.η v' ∈ e.η '' Icc u t :=
      ⟨o', ⟨ho.1.trans hoo'.le, ho't.le⟩, heq⟩
    obtain ⟨q, hq, hqe⟩ := hret v' ⟨htv', hv'S⟩ hmem
    have h1 : o' = q :=
      past hco' ho't (hcu.le.trans hq.1.le) (hq.2.trans hdt) (heq.trans hqe.symm)
    exact ⟨ho.1.trans hoo'.le, h1.le.trans_lt hq.2⟩
  have hv'm : v' ∈ Icc t S := ⟨htv'.le, hv'S⟩
  have hfree : ∀ q ∈ Ico o' d, ∀ w ∈ Ioo t v', e.η q ≠ e.η w := by
    intro q hq w hw h
    have hmem : (q, w) ∈ Z :=
      ⟨⟨⟨ho1.1.trans hq.1, hq.2.le⟩, hw.1.le, hw.2.le.trans hv1.2⟩, h⟩
    have h1 : q ≤ o' := hmax hmem
    have h2 : q = o' := le_antisymm h1 hq.1
    exact hw.2.ne (fut hw.1.le (hw.2.le.trans hv'S) htv'.le hv'S (by rw [← h, h2, heq]))
  obtain ⟨hcl', hNest⟩ := after ho' hv'm heq.symm (simple ho' hv'm heq.symm hfree)
  -- the old point is inside the loop of the later old point
  set C := e.η '' Icc o' v' with hCdef
  have hC : IsJordanCurve C :=
    isJordanCurve_image_loop hcl'.1 hcont.continuousOn hcl'.2.2.1 hcl'.2.1
  have hJ : IsJordanCurve (e.η '' Icc u t) :=
    isJordanCurve_image_loop hut hcont.continuousOn hcl.2.2.1 hcl.2.1
  have hin : e.η o ∈ jordanIn C := by
    have h1 : e.η o ∈ closure (jordanIn C) :=
      closure_mono hNest (mem_closure_jordanIn hJ ⟨o, ⟨ho.1, hot.le⟩, rfl⟩)
    rw [closure_jordanIn hC] at h1
    refine h1.resolve_right ?_
    rintro ⟨w, hw, hwe⟩
    have hcw : c ≤ w := hco'.trans hw.1
    rcases lt_trichotomy w t with hwt | hwt | hwt
    · have h2 := past hcw hwt hcoo hot hwe
      exact absurd (hw.1.trans h2.le) (not_le.2 hoo')
    · have h2 : o = u := past hcoo hot hcu.le hut (by rw [← hwe, hwt]; exact hcl.2.1.symm)
      have h3 := base h2 hj.1 hj.2 he
      exact absurd (htv'.trans hv'j) (by rw [h3]; exact lt_irrefl _)
    · have h2 := fut hwt.le (hw.2.trans hv'S) hj.1 hj.2 (hwe.trans he.symm)
      exact absurd (h2 ▸ hw.2) (not_le.2 hv'j)
  exact N28_1NextExterior.future_avoids_old_inside hg hv'j.le hC hcl'.2.2.2.2.2
    (by rw [he]; exact hin)

/-- **Lemma 1** (`contact_exterior`). -/
theorem contact_exterior {p : Seed} (hp : p.good) (hk : p.q < 4) :
    ∀ᵐ x ∂entrance p, ∀ (F : Frame) (y : Draw) (t : ℝ) (K : ContactData F p x y t),
      ∀ j ∈ Icc t K.S, ∀ o ∈ Ico K.u K.d, x.1.η j = x.1.η o → x.1.closes o j := by
  have hEnt : ∀ᵐ q ∂entrance p, q.1.canonical := (N24_5.isEntrance hp).2.2.1
  have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a := N29_1.ae_logProps hp hk
  have hent : ∀ᵐ q ∂entrance p, N29_1.LogProps q.1 :=
    ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a)
      measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
  filter_upwards [hEnt, hent] with x hx hlog F y t K j hj o ho he
  exact contact_exterior_of (fun T => (hx.2 T).1) hlog.lift K.before K.hud K.hdt K.inj
    K.returns hj ho he

end IGBlueprint.Lib.N28_2
