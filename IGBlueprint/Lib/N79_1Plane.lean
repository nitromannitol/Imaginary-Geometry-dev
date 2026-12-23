import IGBlueprint.S28Graph
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N5_2P

/-!
Two rays of one angle of the whole-plane field: simple pieces of the curves which follow them do not branch. This holds
for every parameter `q` in `(0,4)`, also where the rays touch themselves: only the pieces are asked to be simple. The
merge comes from the contact rule of node 28.4, so it rests on the external results which nodes 27.5 and 28.2 cite.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Plane

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Nest

/-- A simple piece of a curve from a path without intervals of constancy is the path run with a change of time. -/
theorem run_part {g : ℝ → Sph} (hg : ContinuousOn g unitInterval)
    (hloc : ∀ r1 r2 : ℝ, 0 ≤ r1 → r1 < r2 → r2 ≤ 1 → ¬ ∀ r ∈ Icc r1 r2, g r = g r1) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 1) ∧ StrictMonoOn ρ (Icc 0 1) ∧ MapsTo ρ (Icc 0 1) (Icc 0 1) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, ((Curve.ofFun g).part a b).run c = g (ρ c) := by
  obtain ⟨φ, hφm, hφs, hφ⟩ := N5_2Fin.exists_clock hg
  set G : ℝ → Sph := fun s => (Curve.ofFun g).run (a + (b - a) * s) with hGdef
  have hG : ContinuousOn G unitInterval :=
    ((N17_2Window.continuous_run (Curve.ofFun g)).comp (by fun_prop)).continuousOn
  obtain ⟨ψ, hψm, hψs, hψ⟩ := N5_2Fin.exists_clock hG
  have hφc : Continuous φ := hφm.continuous_of_surjective hφs
  have hψc : Continuous ψ := hψm.continuous_of_surjective hψs
  have haI : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab.le, hb⟩
  obtain ⟨ra, hra⟩ := hφs ⟨a, haI⟩
  obtain ⟨rb, hrb⟩ := hφs ⟨b, hbI⟩
  have hrab : (ra : ℝ) < rb := by
    by_contra h
    have := hφm (show rb ≤ ra from not_lt.1 h)
    rw [hra, hrb] at this
    exact absurd hab (not_lt.2 this)
  have hba : 0 < b - a := sub_pos.2 hab
  set χ : ℝ → ℝ := fun r => (ψ (projIcc 0 1 zero_le_one
    (((φ (projIcc 0 1 zero_le_one r) : ℝ) - a) / (b - a))) : ℝ) with hχdef
  have hχc : Continuous χ :=
    continuous_subtype_val.comp (hψc.comp (continuous_projIcc.comp
      (((continuous_subtype_val.comp (hφc.comp continuous_projIcc)).sub continuous_const).div_const _)))
  have hχm : Monotone χ := fun r r' h => by
    refine hψm (monotone_projIcc _ ?_)
    have h1 : (φ (projIcc 0 1 zero_le_one r) : ℝ) ≤ φ (projIcc 0 1 zero_le_one r') := hφm (monotone_projIcc _ h)
    exact div_le_div_of_nonneg_right (sub_le_sub_right h1 _) hba.le
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨s, hs⟩ := hψs 0
    exact le_antisymm ((hψm (show (0 : unitInterval) ≤ s from s.2.1)).trans_eq hs)
      (show (0 : unitInterval) ≤ ψ 0 from (ψ 0).2.1)
  have hψ1 : ψ 1 = 1 := by
    obtain ⟨s, hs⟩ := hψs 1
    exact le_antisymm (show ψ 1 ≤ (1 : unitInterval) from (ψ 1).2.2)
      (hs.symm.trans_le (hψm (show s ≤ (1 : unitInterval) from s.2.2)))
  have hχa : χ ra = 0 := by
    have : projIcc (0 : ℝ) 1 zero_le_one ra = ra := projIcc_val _ _
    simp only [hχdef, this, hra, sub_self, zero_div, projIcc_left]
    exact congrArg Subtype.val hψ0
  have hχb : χ rb = 1 := by
    have : projIcc (0 : ℝ) 1 zero_le_one rb = rb := projIcc_val _ _
    simp only [hχdef, this, hrb, div_self hba.ne', projIcc_right]
    exact congrArg Subtype.val hψ1
  have hrun : ∀ r ∈ Icc (ra : ℝ) rb, ((Curve.ofFun g).part a b).run (χ r) = g r := by
    intro r hr
    have hrI : r ∈ unitInterval := ⟨ra.2.1.trans hr.1, hr.2.trans rb.2.2⟩
    have hp : projIcc (0 : ℝ) 1 zero_le_one r = ⟨r, hrI⟩ := projIcc_of_mem _ hrI
    have h1 : a ≤ (φ ⟨r, hrI⟩ : ℝ) := by
      have := hφm (show ra ≤ ⟨r, hrI⟩ from hr.1)
      rwa [hra] at this
    have h2 : (φ ⟨r, hrI⟩ : ℝ) ≤ b := by
      have := hφm (show ⟨r, hrI⟩ ≤ rb from hr.2)
      rwa [hrb] at this
    have hq : ((φ ⟨r, hrI⟩ : ℝ) - a) / (b - a) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.2 h1) hba.le, (div_le_one hba).2 (sub_le_sub_right h2 _)⟩
    have h3 : χ r = ψ ⟨_, hq⟩ := by simp only [hχdef, hp, projIcc_of_mem zero_le_one hq]
    rw [h3]
    change (Curve.ofFun G).run _ = _
    rw [hψ]
    simp only [hGdef]
    rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
    exact hφ ⟨r, hrI⟩
  have hsm : StrictMonoOn χ (Icc (ra : ℝ) rb) := by
    intro r1 h1 r2 h2 h12
    refine lt_of_le_of_ne (hχm h12.le) fun he => hloc r1 r2 (ra.2.1.trans h1.1) h12 (h2.2.trans rb.2.2) fun r hr => ?_
    have hc : χ r = χ r1 := le_antisymm (he ▸ hχm hr.2) (hχm hr.1)
    rw [← hrun r ⟨h1.1.trans hr.1, hr.2.trans h2.2⟩, ← hrun r1 h1, hc]
  have hmap : MapsTo χ (Icc (ra : ℝ) rb) (Icc 0 1) := fun r hr =>
    ⟨hχa ▸ hχm hr.1, hχb ▸ hχm hr.2⟩
  set F : Icc (ra : ℝ) rb → Icc (0 : ℝ) 1 := fun r => ⟨χ r, hmap r.2⟩ with hF
  have hFm : StrictMono F := fun r r' h => hsm r.2 r'.2 h
  have hFs : Function.Surjective F := by
    intro c
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hrab.le hχc.continuousOn
      (show (c : ℝ) ∈ Icc (χ ra) (χ rb) by rw [hχa, hχb]; exact c.2)
    exact ⟨⟨r, hr⟩, Subtype.ext he⟩
  set e := hFm.orderIsoOfSurjective F hFs with he
  set ρ : ℝ → ℝ := fun c => (e.symm (projIcc 0 1 zero_le_one c) : ℝ) with hρ
  have hρI : ∀ c (hc : c ∈ Icc (0 : ℝ) 1), ρ c = e.symm ⟨c, hc⟩ := fun c hc => by
    simp only [hρ, projIcc_of_mem zero_le_one hc]
  refine ⟨ρ, (continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)).continuousOn,
    fun c hc c' hc' h => ?_, fun c _ => ?_, fun c hc => ?_⟩
  · rw [hρI c hc, hρI c' hc']
    exact e.symm.strictMono (show (⟨c, hc⟩ : Icc (0 : ℝ) 1) < ⟨c', hc'⟩ from h)
  · have := (e.symm (projIcc 0 1 zero_le_one c)).2
    exact ⟨ra.2.1.trans this.1, this.2.trans rb.2.2⟩
  · have h1 : χ (ρ c) = c := by
      rw [hρI c hc]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
    have h2 : ρ c ∈ Icc (ra : ℝ) rb := by
      rw [hρI c hc]; exact (e.symm _).2
    rw [← hrun _ h2, h1]

/-- Two curves which run along two paths, whose common arcs persist, do not branch. -/
theorem noBranch_of_times {x y : ℝ → ℂ} {C D : Curve} (hC : C.Simple) (hD : D.Simple)
    (hyl : ∀ t, LocArc y t) (hM : ∀ s t, Co x y s t → Mat x y s t) {τ σ : ℝ → ℝ}
    (hτc : ContinuousOn τ (Ioc 0 1)) (hτm : StrictMonoOn τ (Ioc 0 1)) (hσc : ContinuousOn σ (Ioc 0 1))
    (hσm : StrictMonoOn σ (Ioc 0 1)) (hCx : ∀ c ∈ Ioc (0 : ℝ) 1, C.run c = pt (x (τ c)))
    (hDy : ∀ c ∈ Ioc (0 : ℝ) 1, D.run c = pt (y (σ c))) : NoBranch C D := by
  intro p0 p q0 q hp0 hpp hp1 hq0 hqq hq1 himg hst
  obtain ⟨g, hg0, hgq, hgc, hgm, hgmap, hgD, -⟩ :=
    arc_change hC hD hp0 hpp.le hp1.le hq0 hqq.le hq1.le himg hst
  set p1 := (p0 + p) / 2 with hp1def
  have hp01 : p0 < p1 := by rw [hp1def]; linarith
  have hp1p : p1 < p := by rw [hp1def]; linarith
  have hsub : Icc p1 p ⊆ Ioc (0 : ℝ) 1 := fun c hc =>
    ⟨(hp0.trans_lt hp01).trans_le hc.1, hc.2.trans hp1.le⟩
  have hsubg : Icc p1 p ⊆ Icc p0 p := Icc_subset_Icc hp01.le le_rfl
  have hgI : MapsTo g (Icc p1 p) (Ioc 0 1) := fun c hc => by
    have h1 : q0 < g c := hg0 ▸ hgm (left_mem_Icc.2 hpp.le) (hsubg hc) (hp01.trans_le hc.1)
    exact ⟨hq0.trans_lt h1, (hgmap (hsubg hc)).2.trans hq1.le⟩
  set s1 := τ p1 with hs1
  set s2 := τ p with hs2
  set t1 := σ (g p1) with ht1
  have hp1m : p1 ∈ Icc p1 p := left_mem_Icc.2 hp1p.le
  have hpm : p ∈ Icc p1 p := right_mem_Icc.2 hp1p.le
  have hτc' : ContinuousOn τ (Icc p1 p) := hτc.mono hsub
  have hτm' : StrictMonoOn τ (Icc p1 p) := hτm.mono hsub
  have h12 : s1 < s2 := hτm' hp1m hpm hp1p
  have hfc : ContinuousOn (fun c => σ (g c)) (Icc p1 p) := hσc.comp (hgc.mono hsubg) hgI
  have hfm : StrictMonoOn (fun c => σ (g c)) (Icc p1 p) := fun c hc c' hc' h =>
    hσm (hgI hc) (hgI hc') (hgm (hsubg hc) (hsubg hc') h)
  have hxy : ∀ c ∈ Icc p1 p, y (σ (g c)) = x (τ c) := fun c hc => by
    have h1 := hgD c (hsubg hc)
    rw [hDy _ (hgI hc), hCx c (hsub hc)] at h1
    exact OnePoint.coe_injective h1
  -- the two paths run together on `[s1, s2]`
  set F : Icc p1 p → Icc s1 s2 := fun c => ⟨τ c, hτm'.monotoneOn hp1m c.2 c.2.1,
    hτm'.monotoneOn c.2 hpm c.2.2⟩ with hF
  have hFm : StrictMono F := fun c c' h => hτm' c.2 c'.2 h
  have hFs : Function.Surjective F := by
    intro s
    obtain ⟨c, hc, he⟩ := intermediate_value_Icc hp1p.le hτc' s.2
    exact ⟨⟨c, hc⟩, Subtype.ext he⟩
  set E := hFm.orderIsoOfSurjective F hFs with hE
  set κ : ℝ → ℝ := fun s => (E.symm (projIcc s1 s2 h12.le s) : ℝ) with hκ
  have hκc : Continuous κ := continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)
  have hκ : ∀ s ∈ Icc s1 s2, κ s ∈ Icc p1 p ∧ τ (κ s) = s := by
    intro s hs
    have h1 : κ s = E.symm ⟨s, hs⟩ := by simp only [hκ, projIcc_of_mem h12.le hs]
    rw [h1]
    exact ⟨(E.symm _).2, congrArg Subtype.val (E.apply_symm_apply ⟨s, hs⟩)⟩
  have hκτ : ∀ c ∈ Icc p1 p, κ (τ c) = c := fun c hc => by
    have h1 := hκ (τ c) ⟨hτm'.monotoneOn hp1m hc hc.1, hτm'.monotoneOn hc hpm hc.2⟩
    exact hτm'.injOn h1.1 hc h1.2
  have hFol : Fol x y s1 s2 (fun s => σ (g (κ s))) := by
    refine ⟨hfc.comp hκc.continuousOn fun s hs => (hκ s hs).1, fun s hs s' hs' h => ?_, fun s hs => ?_⟩
    · refine hfm (hκ s hs).1 (hκ s' hs').1 (lt_of_not_ge fun hle => ?_)
      have h2 := hτm'.monotoneOn (hκ s' hs').1 (hκ s hs).1 hle
      rw [(hκ s hs).2, (hκ s' hs').2] at h2
      exact absurd h (not_lt.2 h2)
    · rw [hxy _ (hκ s hs).1, (hκ s hs).2]
  have hmat : Mat x y s1 t1 := by
    refine hM s1 t1 ⟨s2, h12, _, ?_, hFol⟩
    show σ (g (κ s1)) = σ (g p1)
    rw [hs1, hκτ p1 hp1m]
  obtain ⟨e, he⟩ := hmat
  set e' : ℝ → ℝ := fun s => (e ⟨max s s1, mem_Ici.2 (le_max_right s s1)⟩ : ℝ) with he'
  have he'c : Continuous e' :=
    continuous_subtype_val.comp (e.continuous.comp
      ((continuous_id.max continuous_const).subtype_mk _))
  have he'v : ∀ s (hs : s1 ≤ s), e' s = e ⟨s, hs⟩ := fun s hs => by
    simp only [he']
    congr 2
    exact Subtype.ext (max_eq_left hs)
  have he'y : ∀ s, s1 ≤ s → y (e' s) = x s := fun s hs => by rw [he'v s hs]; exact he ⟨s, hs⟩
  have he'm : StrictMonoOn e' (Ici s1) := fun s hs s' hs' h => by
    rw [he'v s hs, he'v s' hs']
    exact e.strictMono (show (⟨s, hs⟩ : Ici s1) < ⟨s', hs'⟩ from h)
  have he'1 : e' s1 = t1 := by
    rw [he'v s1 le_rfl]
    have h1 : (⟨s1, self_mem_Ici⟩ : Ici s1) = ⊥ := rfl
    rw [h1]
    exact congrArg Subtype.val e.map_bot
  -- the two matchings agree
  set f1 : ℝ → ℝ := fun c => e' (τ c) with hf1
  set f2 : ℝ → ℝ := fun c => σ (g c) with hf2
  have hf1c : ContinuousOn f1 (Icc p1 p) := he'c.comp_continuousOn hτc'
  have hagree : Icc p1 p ⊆ {c | f1 c = f2 c} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have h1 : {c | f1 c = f2 c} ∩ Icc p1 p = Icc p1 p ∩ (fun c => f1 c - f2 c) ⁻¹' {0} := by
        ext c
        simp [sub_eq_zero, and_comm]
      rw [h1]
      exact (hf1c.sub hfc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    · show f1 p1 = f2 p1
      exact he'1
    · rintro c ⟨hc, hcI⟩
      have hcI' : c ∈ Icc p1 p := Ico_subset_Icc_self hcI
      obtain ⟨d, hd, -, hinj⟩ := hyl (f2 c)
      have hnb : Icc (f2 c - d) (f2 c + d) ∈ 𝓝 (f2 c) := Icc_mem_nhds (by linarith) (by linarith)
      have hle : 𝓝[>] c ≤ 𝓝[Icc p1 p] c := by
        rw [← nhdsWithin_Ioc_eq_nhdsGT hcI.2]
        exact nhdsWithin_mono _ fun u hu => ⟨hcI.1.trans hu.1.le, hu.2⟩
      have h1 : ∀ᶠ u in 𝓝[>] c, f1 u ∈ Icc (f2 c - d) (f2 c + d) :=
        ((hf1c c hcI').mono_left hle).eventually (show Icc (f2 c - d) (f2 c + d) ∈ 𝓝 (f1 c) from
          (show f1 c = f2 c from hc) ▸ hnb)
      have h2 : ∀ᶠ u in 𝓝[>] c, f2 u ∈ Icc (f2 c - d) (f2 c + d) := ((hfc c hcI').mono_left hle).eventually hnb
      have h3 : ∀ᶠ u in 𝓝[>] c, u ∈ Icc p1 p :=
        mem_of_superset (Ioc_mem_nhdsGT hcI.2) fun u hu => ⟨hcI.1.trans hu.1.le, hu.2⟩
      filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
      refine hinj hu1 hu2 ?_
      show y (e' (τ u)) = y (σ (g u))
      rw [he'y _ (hτm'.monotoneOn hp1m hu3 hu3.1), hxy u hu3]
  have hep : e' s2 = σ q := by
    have := hagree hpm
    simp only [mem_ofPred_eq, hf1, hf2, hgq] at this
    exact this
  -- the common arc goes on
  have hpI : p ∈ Ioc (0 : ℝ) 1 := hsub hpm
  have hqI : q ∈ Ioc (0 : ℝ) 1 := ⟨hq0.trans_lt hqq, hq1.le⟩
  have h1I : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hlt : e' s2 < σ 1 := hep ▸ hσm hqI h1I hq1
  have hIoc : Ioc p 1 ⊆ Ioc (0 : ℝ) 1 := fun c hc => ⟨hpI.1.trans hc.1, hc.2⟩
  have hev : ∀ᶠ c in 𝓝[>] p, e' (τ c) < σ 1 ∧ c ∈ Ioc p 1 := by
    have h2 : ContinuousWithinAt (fun c => e' (τ c)) (Ioc p 1) p :=
      he'c.continuousAt.comp_continuousWithinAt ((hτc p hpI).mono hIoc)
    rw [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hp1] at h2
    exact (h2.eventually (Iio_mem_nhds hlt)).and (Ioc_mem_nhdsGT hp1)
  obtain ⟨u, hu1, hu⟩ := hev.exists
  have huI : u ∈ Ioc (0 : ℝ) 1 := hIoc hu
  set r := τ u with hr
  have hs2r : s2 < r := hτm hpI huI hu.1
  have her : e' s2 < e' r := he'm h12.le (h12.le.trans hs2r.le) hs2r
  have hsq : Icc q 1 ⊆ Ioc (0 : ℝ) 1 := fun c hc => ⟨hqI.1.trans_le hc.1, hc.2⟩
  obtain ⟨v, hv, hev'⟩ := intermediate_value_Icc hq1.le (hσc.mono hsq) (show e' r ∈ Icc (σ q) (σ 1) from
    ⟨hep ▸ her.le, hu1.le⟩)
  have hvq : q < v := by
    refine lt_of_le_of_ne hv.1 fun h => ?_
    rw [← h, ← hep] at hev'
    exact her.ne hev'
  have hvI : v ∈ Ioc (0 : ℝ) 1 := ⟨hqI.1.trans hvq, hv.2⟩
  refine ⟨u, hu, v, ⟨hvq, hv.2⟩, ?_⟩
  have hpu : Icc p u ⊆ Ioc (0 : ℝ) 1 := fun c hc => ⟨hpI.1.trans_le hc.1, hc.2.trans huI.2⟩
  have hqv : Icc q v ⊆ Ioc (0 : ℝ) 1 := fun c hc => ⟨hqI.1.trans_le hc.1, hc.2.trans hvI.2⟩
  have hτi : τ '' Icc p u = Icc s2 r :=
    Subset.antisymm ((hτm.monotoneOn.mono hpu).image_Icc_subset) (intermediate_value_Icc hu.1.le (hτc.mono hpu))
  have hσi : σ '' Icc q v = Icc (e' s2) (e' r) := by
    rw [hep, ← hev']
    exact Subset.antisymm ((hσm.monotoneOn.mono hqv).image_Icc_subset)
      (intermediate_value_Icc hvq.le (hσc.mono hqv))
  have hei : e' '' Icc s2 r = Icc (e' s2) (e' r) :=
    Subset.antisymm ((he'm.monotoneOn.mono fun s hs => h12.le.trans hs.1).image_Icc_subset)
      (intermediate_value_Icc hs2r.le he'c.continuousOn)
  have hC' : C.run '' Icc p u = (fun s => pt (x s)) '' Icc s2 r := by
    rw [← hτi, image_image]
    exact image_congr fun c hc => hCx c (hpu hc)
  have hD' : D.run '' Icc q v = (fun t => pt (y t)) '' Icc (e' s2) (e' r) := by
    rw [← hσi, image_image]
    exact image_congr fun c hc => hDy c (hqv hc)
  rw [hC', hD', ← hei, image_image]
  exact image_congr fun s hs => by rw [he'y s (h12.le.trans hs.1)]

/-- The exit curve of a ray as it is seen from the point `z`. -/
def seen (e : PlaneRay) (z : ℂ) (T : ℝ) : Curve := (e.prefixTo T).map (translate z)

/-- A simple piece of `seen e z T` runs along the path `t ↦ e.η t + z`. -/
theorem seen_part {e : PlaneRay} {z : ℂ} (hR : Ridge (pos e z) z) (T : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioc 0 1) ∧ StrictMonoOn τ (Ioc 0 1) ∧
      ∀ c ∈ Ioc (0 : ℝ) 1, ((seen e z T).part a b).run c = pt (pos e z (τ c)) ∧ τ c ≤ T := by
  set g : ℝ → Sph := fun r => if r ≤ 0 then pt z else pt (pos e z (T + Real.log r)) with hg
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    rcases lt_trichotomy r 0 with h | rfl | h
    · refine (continuousAt_const (y := pt z)).congr ?_
      filter_upwards [Iio_mem_nhds h] with u hu
      rw [hg]; exact (ite_eq_left (le_of_lt (mem_Iio.1 hu))).symm
    · have h0 : g 0 = pt z := ite_eq_left le_rfl
      rw [ContinuousAt, h0, ← nhdsLE_sup_nhdsGT (0 : ℝ), tendsto_sup]
      refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
      · exact mem_of_superset self_mem_nhdsWithin fun u hu => (ite_eq_left hu).symm
      · have h1 : Tendsto (fun u : ℝ => T + Real.log u) (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        have h2 := (OnePoint.continuous_coe.tendsto z).comp (hR.bot.comp h1)
        refine h2.congr' ?_
        exact mem_of_superset self_mem_nhdsWithin fun u hu => (ite_eq_right (not_le.2 hu)).symm
    · have h1 : ContinuousAt (fun u => pt (pos e z (T + Real.log u))) r :=
        (OnePoint.continuous_coe.comp hR.cont).continuousAt.comp
          (continuousAt_const.add (Real.continuousAt_log h.ne'))
      refine h1.congr ?_
      filter_upwards [Ioi_mem_nhds h] with u hu
      rw [hg]; exact (ite_eq_right (not_le.2 (mem_Ioi.1 hu))).symm
  have hseen : seen e z T = Curve.ofFun g := by
    have h0 : Continuous fun r : ℝ => if r ≤ 0 then pt 0 else pt (e.η (T + Real.log r)) := by
      have h1 : (fun r : ℝ => if r ≤ 0 then pt 0 else pt (e.η (T + Real.log r))) = translate (-z) ∘ g := by
        funext r
        simp only [Function.comp, hg]
        split_ifs
        · show pt 0 = pt (z + -z)
          rw [add_neg_cancel]
        · show pt _ = pt (e.η _ + z + -z)
          rw [add_neg_cancel_right]
      rw [h1]
      exact (N5_2.continuous_translate (-z)).comp hgc
    rw [seen, PlaneRay.prefixTo, N5_2.map_ofFun h0.continuousOn (N5_2.continuous_translate z)]
    congr 1
    funext r
    simp only [Function.comp, hg]
    split_ifs
    · show pt (0 + z) = pt z
      rw [zero_add]
    · rfl
  have hloc : ∀ r1 r2 : ℝ, 0 ≤ r1 → r1 < r2 → r2 ≤ 1 → ¬ ∀ r ∈ Icc r1 r2, g r = g r1 := by
    intro r1 r2 h1 h12 _ h
    set r := (r1 + r2) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    have hrm : r ∈ Ioo r1 r2 := ⟨by rw [hr]; linarith, by rw [hr]; linarith⟩
    obtain ⟨d, hd, -, hinj⟩ := hR.arc (T + Real.log r)
    have h2 : ∀ᶠ u in 𝓝[>] r, T + Real.log u ∈ Icc (T + Real.log r - d) (T + Real.log r + d) ∧ u ∈ Ioo r r2 := by
      refine Filter.Eventually.and ?_ (Ioo_mem_nhdsGT hrm.2)
      have h3 : ContinuousAt (fun u => T + Real.log u) r :=
        continuousAt_const.add (Real.continuousAt_log hr0.ne')
      exact nhdsWithin_le_nhds (h3 (Icc_mem_nhds (by linarith) (by linarith)))
    obtain ⟨u, hu, hu'⟩ := h2.exists
    have h4 : g u = g r := (h u ⟨hrm.1.le.trans hu'.1.le, hu'.2.le⟩).trans (h r ⟨hrm.1.le, hrm.2.le⟩).symm
    rw [hg] at h4
    simp only [ite_eq_right (not_le.2 hr0), ite_eq_right (not_le.2 (hr0.trans hu'.1))] at h4
    have h5 := hinj hu ⟨by linarith, by linarith⟩ (OnePoint.coe_injective h4)
    have h6 : Real.log r < Real.log u := Real.log_lt_log hr0 hu'.1
    linarith
  obtain ⟨ρ, hρc, hρm, hρI, hρ⟩ := run_part hgc.continuousOn hloc ha hab hb
  have hpos : ∀ c ∈ Ioc (0 : ℝ) 1, 0 < ρ c := fun c hc =>
    (hρI (left_mem_Icc.2 zero_le_one)).1.trans_lt
      (hρm (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self hc) hc.1)
  refine ⟨fun c => T + Real.log (ρ c), ?_, fun c hc c' hc' h => ?_, fun c hc => ?_⟩
  · exact continuousOn_const.add
      ((hρc.mono Ioc_subset_Icc_self).log fun c hc => (hpos c hc).ne')
  · have := Real.log_lt_log (hpos c hc) (hρm (Ioc_subset_Icc_self hc) (Ioc_subset_Icc_self hc') h)
    show T + Real.log (ρ c) < T + Real.log (ρ c')
    linarith
  · refine ⟨?_, add_le_of_nonpos_right
      (Real.log_nonpos (hpos c hc).le (hρI (Ioc_subset_Icc_self hc)).2)⟩
    rw [hseen, hρ c (Ioc_subset_Icc_self hc), hg]
    exact ite_eq_right (not_le.2 (hpos c hc))

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- **Common arcs persist.** For almost every plane field, two rays of one angle which run together for a moment run
together ever after. -/
theorem ae_persist (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), Ridge (ln F θ z h) z ∧ Ridge (ln F θ w h) w ∧
      ∀ s t, Co (ln F θ z h) (ln F θ w h) s t → Mat (ln F θ z h) (ln F θ w h) s t := by
  filter_upwards [ae_contact (F := F) IGBlueprint.n27_5 IGBlueprint.n28_2 hk hG hF θ z w, ae_ray hk hF θ z,
    ae_ray hk hF θ w] with h hc h1 h2
  exact ⟨h1.ridge z, h2.ridge w, fun s t hco =>
    mat_of_co (h1.ridge z) (h2.ridge w) (fun a b hab => (hc a b hab).1.keep) hco⟩

/-- **Simple pieces of two rays of one angle do not branch**, however the rays are stopped. -/
theorem ae_noBranch (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ T T' u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((seen (ray F θ z h) z T).part u v).Simple → ((seen (ray F θ w h) w T').part u' v').Simple →
      NoBranch ((seen (ray F θ z h) z T).part u v) ((seen (ray F θ w h) w T').part u' v') := by
  filter_upwards [ae_persist hk hG hF θ z w] with h ⟨h1, h2, hM⟩ T T' u v u' v' hu huv hv hu' huv' hv' hC hD
  obtain ⟨τ, hτc, hτm, hτ⟩ := seen_part (e := ray F θ z h) h1 T hu huv hv
  obtain ⟨σ, hσc, hσm, hσ⟩ := seen_part (e := ray F θ w h) h2 T' hu' huv' hv'
  exact noBranch_of_times hC hD h2.arc hM hτc hτm hσc hσm (fun c hc => (hτ c hc).1) fun c hc => (hσ c hc).1

end IGBlueprint.Lib.N79_1Plane
