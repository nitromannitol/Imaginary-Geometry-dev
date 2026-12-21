import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N62_4LastReal
import IGBlueprint.Lib.N5_4MappedPrefix

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity

/-- On a finite common directed prefix, use the canonical mapped path
clocks to match the original capacity clocks. No joint stopping law is
needed for this deterministic synchronization. -/
theorem matched_capacity_prefix {a b : Stage} (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    {F G : SphereMap} {K L : Set Sph} (hK : IsCompact K) (hL : IsCompact L)
    (haT : a.path.trace⊆K) (hbT : b.path.trace⊆L)
    (hFc : ContinuousOn F K) (hGc : ContinuousOn G L)
    (hFi : InjOn F K) (hGi : InjOn G L)
    (haN : ¬a.path.trace.Subsingleton) (hbN : ¬b.path.trace.Subsingleton)
    {p q : ℝ} (hp : p∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    (he : (a.path.map F).part 0 p=(b.path.map G).part 0 q) :
    ∃ P Q : ℝ≥0,0<P ∧ 0<Q ∧ ∃ φ : ℝ≥0→ℝ≥0,
      StrictMonoOn φ (Icc 0 P) ∧ MapsTo φ (Icc 0 P) (Icc 0 Q) ∧
      SurjOn φ (Icc 0 P) (Icc 0 Q) ∧ φ 0=0 ∧ φ P=Q ∧
      (a.path.part 0 (cl a P)).map F=(a.path.map F).part 0 p ∧
      (b.path.part 0 (cl b Q)).map G=(b.path.map G).part 0 q ∧
      ∀ t∈Icc 0 P,F (pt (a.η t))=G (pt (b.η (φ t))) := by
  let A := N17_2Chart.comp F a.path.rep hFc (fun u=>haT (N17_2Chart.rep_mem_trace a.path u))
  let B := N17_2Chart.comp G b.path.rep hGc (fun u=>hbT (N17_2Chart.rep_mem_trace b.path u))
  obtain ⟨hAs,hAc,hAsurj,hA0,hA1,hArun,hApart⟩ := N5_4.mapped_prefix_clock hK haT hFc hFi haN
  obtain ⟨hBs,hBc,hBsurj,hB0,hB1,hBrun,hBpart⟩ := N5_4.mapped_prefix_clock hL hbT hGc hGi hbN
  obtain ⟨u,hu⟩ := hAsurj ⟨p,hp.1.le,hp.2.le⟩
  obtain ⟨v,hv⟩ := hBsurj ⟨q,hq.1.le,hq.2.le⟩
  have hu0 : (0:unitInterval)<u := by
    refine lt_of_le_of_ne (by simp) ?_
    intro he
    rw [←he,hA0] at hu
    exact hp.1.ne' (congrArg Subtype.val hu.symm)
  have hv0 : (0:unitInterval)<v := by
    refine lt_of_le_of_ne (by simp) ?_
    intro he
    rw [←he,hB0] at hv
    exact hq.1.ne' (congrArg Subtype.val hv.symm)
  have hu1 : u<1 := by
    refine lt_of_le_of_ne u.2.2 ?_
    intro he
    rw [he,hA1] at hu
    exact hp.2.ne (congrArg Subtype.val hu.symm)
  have hv1 : v<1 := by
    refine lt_of_le_of_ne v.2.2 ?_
    intro he
    rw [he,hB1] at hv
    exact hq.2.ne (congrArg Subtype.val hv.symm)
  have haLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
  have hbLife : 0<b.life := by rw [hbTop]; exact ENNReal.zero_lt_top
  obtain ⟨P,hP,hPc,-⟩ := exists_alive_time_of_run ha haW ha0 haLife
    (show (u:ℝ)∈Ico 0 1 from ⟨u.2.1,hu1⟩)
  obtain ⟨Q,hQ,hQc,-⟩ := exists_alive_time_of_run hb hbW hb0 hbLife
    (show (v:ℝ)∈Ico 0 1 from ⟨v.2.1,hv1⟩)
  have hLa := clock_raw_pos_alive ha haW ha0 haLife
  have hLb := clock_raw_pos_alive hb hbW hb0 hbLife
  have hcl0 (a : Stage) (hL : 0<Curve.clock (PathMeasurable.raw a) 1) : cl a 0=0 := by
    unfold cl
    simp only [NNReal.coe_zero,zero_div]
    exact phr_zero hL
  have hP0 : 0<P := by
    by_contra hn
    have he : P=0 := le_antisymm (le_of_not_gt hn) (by positivity)
    rw [he,hcl0 a hLa] at hPc
    exact (ne_of_gt hu0) (Subtype.ext hPc.symm)
  have hQ0 : 0<Q := by
    by_contra hn
    have he : Q=0 := le_antisymm (le_of_not_gt hn) (by positivity)
    rw [he,hcl0 b hLb] at hQc
    exact (ne_of_gt hv0) (Subtype.ext hQc.symm)
  let f (t : ℝ≥0) : ℝ := (N4_3Rep.Phi A ⟨cl a t,cl_mem a t⟩:ℝ)
  let g (t : ℝ≥0) : ℝ := (N4_3Rep.Phi B ⟨cl b t,cl_mem b t⟩:ℝ)
  have hfs : StrictMono f := fun t v htv=>hAs (cl_strict ha haS hLa
    (by rw [haTop]; exact ENNReal.coe_lt_top) (by rw [haTop]; exact ENNReal.coe_lt_top) htv)
  have hgs : StrictMono g := fun t v htv=>hBs (cl_strict hb hbS hLb
    (by rw [hbTop]; exact ENNReal.coe_lt_top) (by rw [hbTop]; exact ENNReal.coe_lt_top) htv)
  have hfc : Continuous f := continuous_subtype_val.comp (hAc.comp ((continuous_cl a).subtype_mk _))
  have hgc : Continuous g := continuous_subtype_val.comp (hBc.comp ((continuous_cl b).subtype_mk _))
  have hf0 : f 0=0 := by
    change (N4_3Rep.Phi A ⟨cl a 0,cl_mem a 0⟩:ℝ)=0
    rw [show (⟨cl a 0,cl_mem a 0⟩:unitInterval)=0 from Subtype.ext (hcl0 a hLa),hA0]
    rfl
  have hg0 : g 0=0 := by
    change (N4_3Rep.Phi B ⟨cl b 0,cl_mem b 0⟩:ℝ)=0
    rw [show (⟨cl b 0,cl_mem b 0⟩:unitInterval)=0 from Subtype.ext (hcl0 b hLb),hB0]
    rfl
  have hfP : f P=p := by
    change (N4_3Rep.Phi A ⟨cl a P,cl_mem a P⟩:ℝ)=p
    rw [show (⟨cl a P,cl_mem a P⟩:unitInterval)=u from Subtype.ext hPc,hu]
  have hgQ : g Q=q := by
    change (N4_3Rep.Phi B ⟨cl b Q,cl_mem b Q⟩:ℝ)=q
    rw [show (⟨cl b Q,cl_mem b Q⟩:unitInterval)=v from Subtype.ext hQc,hv]
  let m (t : ℝ≥0) := q/p*f t
  have hms : StrictMono m := fun t v htv=>mul_lt_mul_of_pos_left (hfs htv) (div_pos hq.1 hp.1)
  have hmc : Continuous m := continuous_const.mul hfc
  have hm0 : m 0=0 := by simp [m,hf0]
  have hmP : m P=q := by dsimp [m]; rw [hfP]; field_simp [hp.1.ne']
  have hmb : BijOn m (Icc 0 P) (Icc 0 q) := by
    refine ⟨fun t ht=>⟨hm0 ▸ hms.monotone ht.1,hmP ▸ hms.monotone ht.2⟩,hms.injective.injOn,?_⟩
    change Icc 0 q⊆m '' Icc 0 P
    simpa only [hm0,hmP] using (intermediate_value_Icc (show (0:ℝ≥0)≤P by positivity) hmc.continuousOn)
  have hgb : BijOn g (Icc 0 Q) (Icc 0 q) := by
    refine ⟨fun t ht=>⟨hg0 ▸ hgs.monotone ht.1,hgQ ▸ hgs.monotone ht.2⟩,hgs.injective.injOn,?_⟩
    change Icc 0 q⊆g '' Icc 0 Q
    simpa only [hg0,hgQ] using (intermediate_value_Icc (show (0:ℝ≥0)≤Q by positivity) hgc.continuousOn)
  let φ := Function.invFunOn g (Icc 0 Q) ∘ m
  have hφm : MapsTo φ (Icc 0 P) (Icc 0 Q) := hgb.2.2.mapsTo_invFunOn.comp hmb.1
  have hφs : SurjOn φ (Icc 0 P) (Icc 0 Q) := by
    intro v hv
    obtain ⟨t,ht,he⟩ := hmb.2.2 (hgb.1 hv)
    refine ⟨t,ht,?_⟩
    change Function.invFunOn g (Icc 0 Q) (m t)=v
    rw [he]
    exact hgb.2.1.leftInvOn_invFunOn hv
  have hφEq (t : ℝ≥0) (ht : t∈Icc 0 P) : g (φ t)=m t := hgb.2.2.rightInvOn_invFunOn (hmb.1 ht)
  have hφmono : StrictMonoOn φ (Icc 0 P) := by
    intro t ht v hv htv
    by_contra! hn
    exact (hms htv).not_ge (by simpa only [hφEq t ht,hφEq v hv] using hgs.monotone hn)
  have hφ0 : φ 0=0 := hgs.injective (by rw [hφEq 0 ⟨le_rfl,by positivity⟩,hm0,hg0])
  have hφP : φ P=Q := hgs.injective (by rw [hφEq P ⟨by positivity,le_rfl⟩,hmP,hgQ])
  have hpreA : (a.path.part 0 (cl a P)).map F=(a.path.map F).part 0 p := by
    rw [hApart ⟨cl a P,cl_mem a P⟩]
    change (a.path.map F).part 0 (f P)=(a.path.map F).part 0 p
    rw [hfP]
  have hpreB : (b.path.part 0 (cl b Q)).map G=(b.path.map G).part 0 q := by
    rw [hBpart ⟨cl b Q,cl_mem b Q⟩]
    change (b.path.map G).part 0 (g Q)=(b.path.map G).part 0 q
    rw [hgQ]
  refine ⟨P,Q,hP0,hQ0,φ,hφmono,hφm,hφs,hφ0,hφP,hpreA,hpreB,?_⟩
  intro t ht
  have hAt := hArun ⟨cl a t,cl_mem a t⟩
  have hBt := hBrun ⟨cl b (φ t),cl_mem b (φ t)⟩
  change (a.path.map F).run (f t)=F (a.path.run (cl a t)) at hAt
  change (b.path.map G).run (g (φ t))=G (b.path.run (cl b (φ t))) at hBt
  rw [run_cl_eq ha hLa] at hAt
  rw [run_cl_eq hb hLb] at hBt
  have hft : f t∈Icc 0 p := ⟨hf0 ▸ hfs.monotone ht.1,hfP ▸ hfs.monotone ht.2⟩
  have hz : f t/p∈unitInterval := ⟨div_nonneg hft.1 hp.1.le,(div_le_one hp.1).mpr hft.2⟩
  have h1 : p*(f t/p)=f t := by field_simp [hp.1.ne']
  have h2 : q*(f t/p)=g (φ t) := by rw [hφEq t ht]; dsimp [m]; ring
  rw [←hAt,←hBt,←h1,←h2,←N14_1.run_prefix (Ioo_subset_Icc_self hp) hz,
    ←N14_1.run_prefix (Ioo_subset_Icc_self hq) hz,he]

end IGBlueprint.Lib.N62_4
