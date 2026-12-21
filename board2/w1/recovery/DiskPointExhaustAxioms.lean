import IGBlueprint.Lib.N21_1DiskCoordRead
import IGBlueprint.Lib.N21_1DiskForwardStep
import IGBlueprint.Lib.N21_1DiskDyadStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad exists_dyad_btwn)
open IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N21_3 (norm_diskSol_le radialMap_toNNReal continuousOn_radialMap2)

theorem exists_nnreal_dyad_btwn {s t : ℝ≥0} (h : s<t) : ∃ j k : ℕ,s<dyad j k ∧ dyad j k<t := by
  obtain ⟨j,k,hs,ht⟩ := exists_dyad_btwn (ζ := (t:ℝ≥0∞)) (by exact_mod_cast h)
  exact ⟨j,k,hs,by exact_mod_cast ht⟩

/-- Failure of one of the compact survivor bounds at a sampled clock. -/
def diskPointBad (a : CircleWord) (q b : ℝ) (r : Radial) (B : Angle) (z : ℂ) (ρ n : ℝ) (t : ℝ≥0) : Prop :=
  r.life≤(t:ℝ≥0∞) ∨ z∉r.dom t ∨ ρ<‖r.g t z‖ ∨ n < |B t| ∨ n<∫ u in (0:ℝ)..t,‖diskCoordDensity a q b r z u‖

def diskPointStop (a : CircleWord) (q b : ℝ) (r : Radial) (B : Angle) (z : ℂ) (ρ n : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  diskDyadStop T (diskPointBad a q b r B z ρ n)

/-- The stopped time has a surviving image within the compact disk and
lies through the true lifetime. -/
theorem diskPointStop_survives {q b : ℝ} (a : CircleWord) (r : Radial) (B : Angle)
    (hc : Continuous r.W) {z : ℂ} {ρ n : ℝ} (hz : z∈D) (hρ : ρ<1) (hzn : ‖z‖≤ρ) (T : ℝ≥0) :
    let σ := diskPointStop a q b r B z ρ n T
    (σ:ℝ≥0∞)≤r.life ∧ z∈r.dom σ ∧ ‖r.g σ z‖≤ρ := by
  let σ := diskPointStop a q b r B z ρ n T
  have hGood (j k : ℕ) (h : dyad j k<σ) : ¬diskPointBad a q b r B z ρ n (dyad j k) :=
    diskDyadStop_good_before _ _ j k h
  have hLife : (σ:ℝ≥0∞)≤r.life := by
    by_contra! hn
    have hfin : r.life≠∞ := ne_top_of_lt hn
    have hlt : r.life.toNNReal<σ := by exact_mod_cast (show (r.life.toNNReal:ℝ≥0∞)<(σ:ℝ≥0∞) by rwa [ENNReal.coe_toNNReal hfin])
    obtain ⟨j,k,h1,h2⟩ := exists_nnreal_dyad_btwn hlt
    apply hGood j k h2
    exact Or.inl (by rw [← ENNReal.coe_toNNReal hfin]; exact_mod_cast h1.le)
  have hBefore (s : ℝ≥0) (hs : s<σ) : z∈r.dom s ∧ ‖r.g s z‖≤ρ := by
    obtain ⟨j,k,h1,h2⟩ := exists_nnreal_dyad_btwn hs
    have h := hGood j k h2
    unfold diskPointBad at h
    have hz' : z∈r.dom (dyad j k) := Classical.not_not.1 (fun hh => h (Or.inr (Or.inl hh)))
    have hn : ‖r.g (dyad j k) z‖≤ρ := le_of_not_gt (fun hh => h (Or.inr (Or.inr (Or.inl hh))))
    have hz'' := radial_dom_subset_before h1.le hz'
    obtain ⟨y,hy⟩ := hz'
    have hy1 := radialMap_toNNReal hy (u := (s:ℝ)) ⟨s.2,by exact_mod_cast h1.le⟩
    have hy2 := radialMap_eq hy
    refine ⟨hz'',?_⟩
    change ‖radialMap r.W s z‖≤ρ
    have hey : radialMap r.W s z=y (s:ℝ) := by simpa only [Real.toNNReal_coe] using hy1
    rw [hey]
    exact (norm_diskSol_le hy ⟨s.2,by exact_mod_cast h1.le⟩).trans (hy2 ▸ hn)
  have hzσ : z∈r.dom σ := radialDomain_of_bounded_before hc hz hρ hBefore
  refine ⟨hLife,hzσ,?_⟩
  change ‖r.g σ z‖≤ρ
  by_cases hσ : σ=0
  · rw [hσ] at hzσ ⊢
    have h0 := radial_image_eq_integral hc hzσ
    simp only [NNReal.coe_zero,intervalIntegral.integral_same,add_zero] at h0
    rwa [h0]
  · have hW := contW hc σ
    have hcont : ContinuousOn (fun s : ℝ≥0 => ‖r.g s z‖) (Icc 0 σ) := by
      apply continuous_norm.comp_continuousOn
      have hg : ContinuousOn (fun u : ℝ => r.g u.toNNReal z) (Icc 0 (σ:ℝ)) :=
        (continuousOn_radialMap2 (RadGen.isOpen_radialDomain hW) (RadGen.continuousOn_radialMap hW)).comp
          (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,hzσ⟩)
      have hm : MapsTo (fun s : ℝ≥0 => (s:ℝ)) (Icc 0 σ) (Icc 0 (σ:ℝ)) := fun s hs => ⟨s.2,by exact_mod_cast hs.2⟩
      have h := hg.comp NNReal.continuous_coe.continuousOn hm
      simpa only [Function.comp_def,Real.toNNReal_coe] using h
    have hm : σ∈closure (Ico (0:ℝ≥0) σ) := by rw [closure_Ico (Ne.symm hσ)]; exact right_mem_Icc.2 zero_le
    exact ContinuousWithinAt.closure_le hm ((hcont σ (right_mem_Icc.2 zero_le)).mono Ico_subset_Icc_self) continuousWithinAt_const (fun s (hs : s∈Ico 0 σ) => (hBefore s hs.2).2)


/-- At a finite dyadic protection stop the accumulated coordinate
variation is bounded by its cutoff. -/
theorem diskPointStop_variation {q b : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q (b/Real.sqrt q) a B) {z : ℂ} {ρ n : ℝ} (hz : z∈D) (hρ : ρ<1) (hzn : ‖z‖≤ρ)
    (hn : 0≤n) (T : ℝ≥0) :
    let σ := diskPointStop a q b r B z ρ n T
    ∫ u in (0:ℝ)..σ,‖diskCoordDensity a q b r z u‖≤n := by
  let σ := diskPointStop a q b r B z ρ n T
  have ⟨hLife,hzσ,hNorm⟩ := diskPointStop_survives (q := q) (b := b) (n := n) a r B hs.1.1 hz hρ hzn T
  have hi := (diskCoordAt_eq_integral hq hs hLife hzσ).1.norm
  have hBefore (s : ℝ≥0) (hst : s<σ) : (∫ u in (0:ℝ)..s,‖diskCoordDensity a q b r z u‖)≤n := by
    obtain ⟨j,k,h1,h2⟩ := exists_nnreal_dyad_btwn hst
    have hGood := diskDyadStop_good_before T (diskPointBad a q b r B z ρ n) j k h2
    have hh : (∫ u in (0:ℝ)..dyad j k,‖diskCoordDensity a q b r z u‖)≤n :=
      le_of_not_gt (fun h => hGood (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    have hd0 : (0:ℝ)≤(dyad j k:ℝ) := (dyad j k).2
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(s:ℝ) from s.2)]
    rw [intervalIntegral.integral_of_le hd0] at hh
    apply le_trans _ hh
    apply setIntegral_mono_set (hi.1.mono_set (Ioc_subset_Ioc_right (by exact_mod_cast h2.le)))
      (ae_of_all _ fun u => norm_nonneg _)
    exact ae_of_all _ fun _ hu => ⟨hu.1,hu.2.trans (by exact_mod_cast h1.le)⟩
  by_cases hσ : σ=0
  · change (∫ u in (0:ℝ)..(σ:ℝ),‖diskCoordDensity a q b r z u‖)≤n
    rw [hσ]
    simpa using hn
  have hi' : IntervalIntegrable (fun u => ‖diskCoordDensity a q b r z u‖) volume 0 (σ:ℝ) := hi
  have hiC := intervalIntegral.continuousOn_primitive_interval' hi' left_mem_uIcc
  have hc : ContinuousOn (fun s : ℝ≥0 => ∫ u in (0:ℝ)..s,‖diskCoordDensity a q b r z u‖) (Icc 0 σ) := by
    have he : ContinuousOn (fun s : ℝ => ∫ u in (0:ℝ)..s,‖diskCoordDensity a q b r z u‖) (Icc 0 (σ:ℝ)) := by
      simpa only [uIcc_of_le (show (0:ℝ)≤(σ:ℝ) from σ.2)] using hiC
    exact he.comp NNReal.continuous_coe.continuousOn (fun s (hs : s∈Icc 0 σ) => ⟨s.2,by exact_mod_cast hs.2⟩)
  have hm : σ∈closure (Ico (0:ℝ≥0) σ) := by rw [closure_Ico (Ne.symm hσ)];exact right_mem_Icc.2 zero_le
  exact ContinuousWithinAt.closure_le hm ((hc σ (right_mem_Icc.2 zero_le)).mono Ico_subset_Icc_self) continuousWithinAt_const
    (fun s (hs : s∈Ico 0 σ) => hBefore s hs.2)

/-- The Brownian coordinate is also bounded at every clock through the
finite stop, by continuity and dense dyadic sampling. -/
theorem diskPointStop_brownian (a : CircleWord) (q b : ℝ) (r : Radial) (B : Angle) (hB : Continuous B)
    {z : ℂ} {ρ n : ℝ} (hB0 : |B 0|≤n) (T : ℝ≥0) :
    let σ := diskPointStop a q b r B z ρ n T
    ∀ t≤σ,|B t|≤n := by
  let σ := diskPointStop a q b r B z ρ n T
  have hBefore (s : ℝ≥0) (hs : s<σ) : |B s|≤n := by
    by_contra! h
    have hN : ∀ᶠ (t : ℝ≥0) in 𝓝 s, n < |B t| := ((continuous_abs.comp hB).continuousAt.eventually (Ioi_mem_nhds h))
    obtain ⟨ε,hε,hεs⟩ := Metric.eventually_nhds_iff.1 hN
    let δ : ℝ≥0 := (ε/2).toNNReal
    have hδ : 0<δ := Real.toNNReal_pos.2 (half_pos hε)
    obtain ⟨j,k,h1,h2⟩ := exists_nnreal_dyad_btwn (show s < min σ (s+δ) from lt_min hs (lt_add_of_pos_right _ hδ))
    have hdist : dist (dyad j k) s<ε := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h1.le))]
      have hh := h2.trans_le (min_le_right _ _)
      have hδe : (δ:ℝ)=ε/2 := Real.coe_toNNReal _ (half_pos hε).le
      have hh' : (dyad j k:ℝ)<(s:ℝ)+δ := by exact_mod_cast hh
      rw [hδe] at hh'
      linarith
    exact diskDyadStop_good_before T (diskPointBad a q b r B z ρ n) j k (h2.trans_le (min_le_left _ _))
      (Or.inr (Or.inr (Or.inr (Or.inl (hεs hdist)))))
  change ∀ t≤σ,|B t|≤n
  intro t ht
  rcases ht.lt_or_eq with h|rfl
  · exact hBefore t h
  by_cases hσ : σ=0
  · simpa [hσ] using hB0
  have hm : σ∈closure (Ico (0:ℝ≥0) σ) := by rw [closure_Ico (Ne.symm hσ)];exact right_mem_Icc.2 zero_le
  exact ContinuousWithinAt.closure_le hm (continuous_abs.comp hB).continuousWithinAt continuousWithinAt_const (fun u (hu : u∈Ico 0 σ) => hBefore u hu.2)

/-- The compact-point protection stop is a genuine stopping time for
any right-continuous radial observing filtration. -/
theorem isStoppingTime_diskPointStop {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    [F.IsRightContinuous] {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hX : Adapted F (fun t ω => (X ω).past t)) (hB : Adapted F B)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (a : CircleWord) (q b : ℝ) (z : ℂ) (ρ n : ℝ) (T : ℝ≥0) :
    IsStoppingTime F (fun ω => (diskPointStop a q b (X ω) (B · ω) z ρ n T:WithTop ℝ≥0)) := by
  apply isStoppingTime_diskDyadStop
  intro j k
  let t := dyad j k
  let p (ω : Ω) := encodePast (X ω) t
  have hp : Measurable[F t] p := adapted_encodePast hX t
  letI : MeasurableSpace Ω := F t
  let E := {ω | (p ω).2.2≤(t:ℝ≥0∞)}
  let S := {ω | z∈radialDomain (decodeAngle (p ω).1) t}
  let G := {ω | ρ<‖diskMapRead ((p ω).1,t,z)‖}
  let V := {ω | n<diskVariationRead a q b z (p ω,t)}
  let H := {ω | n < |B t ω|}
  have hE : MeasurableSet E := measurableSet_le hp.snd.snd measurable_const
  have hS : MeasurableSet S := (hp.fst.prodMk (measurable_const.prodMk measurable_const)) measurableSet_diskSurvives
  have hG : MeasurableSet G := measurableSet_lt measurable_const ((measurable_diskMapRead.comp
    (hp.fst.prodMk (measurable_const.prodMk measurable_const))).norm)
  have hV : MeasurableSet V := measurableSet_lt measurable_const ((measurable_diskVariationRead a q b z).comp
    (hp.prodMk measurable_const))
  have hH : MeasurableSet H := measurableSet_lt measurable_const ((hB t).abs)
  have he : {ω | diskPointBad a q b (X ω) (B · ω) z ρ n t}=E∪Sᶜ∪G∪H∪V := by
    ext ω
    have hEs : ((p ω).2.2≤(t:ℝ≥0∞)) ↔ (X ω).life≤(t:ℝ≥0∞) := by
      change (if (X ω).life≤(t:ℝ≥0∞) then (X ω).life else ⊤)≤(t:ℝ≥0∞) ↔ _
      by_cases hh : (X ω).life≤(t:ℝ≥0∞)
      · simp [hh]
      · rw [if_neg hh]
        exact iff_of_false (fun h => ENNReal.coe_ne_top (top_le_iff.1 h)) hh
    have hSs := (diskMapRead_past (hc ω) (s := t) (t := t) le_rfl z).1
    by_cases hz : z∈(X ω).dom t
    · have hGs := (diskMapRead_past (hc ω) (s := t) (t := t) le_rfl z).2 hz
      have hVs := diskVariationRead_past a q b (hc ω) z t hz
      simp only [diskPointBad,E,S,G,H,V,p,mem_setOf_eq,mem_union,mem_compl_iff,hEs,hSs,hGs,hVs,hz,not_true_eq_false,or_false]
      tauto
    · have hSn := fun h => hz (hSs.1 h)
      simp only [diskPointBad,E,S,G,H,V,p,mem_setOf_eq,mem_union,mem_compl_iff,hEs,hSs,hz,not_false_eq_true,or_true,true_or]
  change MeasurableSet {ω | diskPointBad a q b (X ω) (B · ω) z ρ n t}
  rw [he]
  exact ((((hE.union hS.compl).union hG).union hH).union hV)


/-- Any strictly live finite cut at a surviving point is eventually
covered by protection levels with sufficiently large compact bounds. -/
theorem diskPointStop_eq_horizon {q b : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q (b/Real.sqrt q) a B) {z : ℂ} {T : ℝ≥0} (hT : (T:ℝ≥0∞)<r.life)
    (hz : z∈r.dom T) {ρ n : ℝ} (hρ : ‖r.g T z‖≤ρ)
    (hV : (∫ u in (0:ℝ)..T,‖diskCoordDensity a q b r z u‖)≤n)
    (hB : ∀ t≤T,|B t|≤n) : diskPointStop a q b r B z ρ n T=T := by
  apply le_antisymm (diskDyadStop_le _ _) (le_diskDyadStop_of_good _ _ le_rfl ?_)
  intro j k hlt
  let t := dyad j k
  have ht : t≤T := hlt.le
  have hz' := radial_dom_subset_before ht hz
  have hn : ‖r.g t z‖≤ρ := by
    obtain ⟨y,hy⟩ := hz
    have he : r.g t z=y t := by
      have h := radialMap_toNNReal hy (u := (t:ℝ)) ⟨t.2,by exact_mod_cast ht⟩
      change radialMap r.W t z=y (t:ℝ)
      simpa only [Real.toNNReal_coe] using h
    rw [he]
    exact (norm_diskSol_le hy ⟨t.2,by exact_mod_cast ht⟩).trans (radialMap_eq hy ▸ hρ)
  have hi := (diskCoordAt_eq_integral hq hs hT.le hz).1.norm
  have hv : (∫ u in (0:ℝ)..t,‖diskCoordDensity a q b r z u‖)≤n := by
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at hV
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(t:ℝ) from t.2)]
    exact (setIntegral_mono_set hi.1 (ae_of_all _ fun u => norm_nonneg _)
      (ae_of_all _ fun _ hu => ⟨hu.1,hu.2.trans (by exact_mod_cast ht)⟩)).trans hV
  have hl : ¬r.life≤(t:ℝ≥0∞) := not_le_of_gt ((ENNReal.coe_le_coe.2 ht).trans_lt hT)
  unfold diskPointBad
  push_neg
  exact ⟨lt_of_not_ge hl,hz',hn,hB t ht,hv⟩

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskPointStop_survives
#print axioms IGBlueprint.Lib.N21_1Pair.diskPointStop_variation
#print axioms IGBlueprint.Lib.N21_1Pair.diskPointStop_brownian
#print axioms IGBlueprint.Lib.N21_1Pair.isStoppingTime_diskPointStop
#print axioms IGBlueprint.Lib.N21_1Pair.diskPointStop_eq_horizon
