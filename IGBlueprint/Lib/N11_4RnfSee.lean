import IGBlueprint.Lib.N11_4RnoTyp
import IGBlueprint.Lib.N11_4RnfLim
import IGBlueprint.Lib.N11_4RnfSid

/-! # Node 11.4, `FlowStep`: the chart near a seen point -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive continuous_shiftDrive shiftDrive_zero)

namespace IGBlueprint.Lib.N11_4Rnf

open IGBlueprint IGBlueprint.Lib.N11_1Rep IGBlueprint.Lib.N11_4Rno

/-- One component with its limit chart: what is used of the path. -/
structure Comp (a : Stage) (O : Set ℂ) (Y : ℂ → ℂ) (τ : ℝ≥0∞) (v c : ℝ≥0 → ℝ) : Prop where
  cont : Continuous a.toDrive.realDriver
  zero : a.toDrive.realDriver 0 = 0
  half : O ⊆ H
  tpos : 0 < τ
  off : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → ∀ z ∈ O, z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s
  bij : BijOn Y O H
  pos : ∀ᶠ s in tail τ, 0 < c s
  conv : ∀ z ∈ O, Tendsto (fun s : ℝ≥0 => (fwdMap a.toDrive.realDriver s z - (v s : ℝ)) / (c s : ℝ)) (tail τ) (𝓝 (Y z))

/-- The driver after the time `s`. -/
abbrev Dr (a : Stage) (s : ℝ≥0) : ℝ → ℝ := shiftDrive a.toDrive.realDriver s

/-- The chart `Z` near a seen point `q`, and the flow `f` after the time `s`. -/
structure Seat (a : Stage) (O : Set ℂ) (Y : ℂ → ℂ) (τ : ℝ≥0∞) (v c : ℝ≥0 → ℝ) (s : ℝ≥0) (q ρ : ℝ) (Z : ℂ → ℂ)
    (f : ℝ≥0 → ℂ → ℂ) : Prop where
  sym : Sym Z q ρ
  eq : ∀ z ∈ ball (q : ℂ) ρ, 0 < z.im → Z z = Y (Inv a s z)
  sub : ∀ z ∈ ball (q : ℂ) ρ, 0 < z.im → Inv a s z ∈ O
  flow : ∀ s' : ℝ≥0, s ≤ s' → (s' : ℝ≥0∞) < τ → Sym (f s') q ρ ∧ (∀ z ∈ ball (q : ℂ) ρ, 0 < z.im → f s' z = fwdMap (Dr a s) (s' - s) z) ∧
    ∀ t : ℝ, (t : ℂ) ∈ ball (q : ℂ) ρ → Liv (Dr a s) (s' - s) t ∧ f s' t = fwdMap (Dr a s) (s' - s) t
  lim : ∀ z ∈ ball (q : ℂ) ρ, Tendsto (fun s' : ℝ≥0 => (f s' z - (v s' : ℝ)) / (c s' : ℝ)) (tail τ) (𝓝 (Z z))

variable {a : Stage} {O : Set ℂ} {Y : ℂ → ℂ} {τ : ℝ≥0∞} {v c : ℝ≥0 → ℝ} {s s' : ℝ≥0} {x q ρ : ℝ} {Z : ℂ → ℂ} {f : ℝ≥0 → ℂ → ℂ}

theorem sub_nn {s s' : ℝ≥0} (h : s ≤ s') : (0 : ℝ) ≤ s' - s := sub_nonneg.2 (NNReal.coe_le_coe.2 h)

namespace Comp

variable (h : Comp a O Y τ v c)
include h

/-- The composition of the flow. -/
theorem step (hss : s ≤ s') (hs' : (s' : ℝ≥0∞) < τ) {z : ℂ} (hz : z ∈ O) :
    fwdMap a.toDrive.realDriver s z ∈ QuantumZipper.H \ fwdHull (Dr a s) (s' - s) ∧
      fwdMap (Dr a s) (s' - s) (fwdMap a.toDrive.realDriver s z) = fwdMap a.toDrive.realDriver s' z := by
  have h2 := InteractingSLE.fwdMap_add_shift h.cont h.zero (s := s) (r := s' - s) s.coe_nonneg (sub_nn hss) (z := z)
  rw [add_sub_cancel] at h2
  exact h2 (h.off s' hs' z hz)

theorem inv_map (hs : (s : ℝ≥0∞) < τ) {z : ℂ} (hz : z ∈ O) : Inv a s (fwdMap a.toDrive.realDriver s z) = z :=
  QuantumZipper.RS.fwdMapInv_fwdMap h.cont h.zero s.coe_nonneg (h.off s hs z hz)

theorem map_inv {z : ℂ} (hz : 0 < z.im) : fwdMap a.toDrive.realDriver s (Inv a s z) = z :=
  QuantumZipper.RS.fwdMap_fwdMapInv h.cont h.zero s.coe_nonneg hz

theorem back_eq {z : ℂ} (hz : z ∈ O) : invFunOn Y O (Y z) = z := h.bij.injOn.leftInvOn_invFunOn hz

theorem back_mem {ζ : ℂ} (hζ : 0 < ζ.im) : invFunOn Y O ζ ∈ O ∧ Y (invFunOn Y O ζ) = ζ :=
  ⟨h.bij.surjOn.mapsTo_invFunOn hζ, h.bij.surjOn.rightInvOn_invFunOn hζ⟩

/-- **A seen point has a chart.** -/
theorem seat (hs : (s : ℝ≥0∞) < τ) (hv : View a O Y s x q) : ∃ ρ Z f, Seat a O Y τ v c s q ρ Z f ∧ Z q = x := by
  have := tail_neBot h.tpos
  obtain ⟨r, hr, hsub⟩ := hv.sub
  have hV := continuous_shiftDrive h.cont s
  have hV0 := shiftDrive_zero a.toDrive.realDriver s
  have hdis : ∀ s' : ℝ≥0, s ≤ s' → (s' : ℝ≥0∞) < τ → Disjoint (ball (q : ℂ) r) (fwdHull (Dr a s) (s' - s)) := fun s' h1 h2 => by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h3 := (h.step h1 h2 (hsub z ⟨hz, hz'.1⟩)).1
    rw [h.map_inv hz'.1] at h3
    exact h3.2 hz'
  have h00 : (0 : ℂ) ∉ ball (q : ℂ) r := by
    obtain ⟨s', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
    have h3 : s < s' := ENNReal.coe_lt_coe.1 h1
    exact zero_near hV hV0 (sub_pos.2 (NNReal.coe_lt_coe.2 h3)) (hdis s' h3.le h2)
  set ρ := rad (r / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := rad_pos (half_pos hr) (by norm_num)
  have hρr : ball (q : ℂ) ρ ⊆ ball (q : ℂ) r := ball_subset_ball (rad_lt hr).le
  have hex : ∀ s' : ℝ≥0, ∃ (f : ℂ → ℂ) (A : ℝ), s ≤ s' → (s' : ℝ≥0∞) < τ → NearLin f q ρ (1 / 2) A ∧
      EqOn f (fwdMap (Dr a s) (s' - s)) (ball (q : ℂ) ρ ∩ QuantumZipper.H) ∧
      ∀ t : ℝ, (t : ℂ) ∈ ball (q : ℂ) ρ → Liv (Dr a s) (s' - s) t ∧ f t = fwdMap (Dr a s) (s' - s) t := fun s' => by
    by_cases h1 : s ≤ s' ∧ (s' : ℝ≥0∞) < τ
    · obtain ⟨f, A, h2⟩ := flow_nearLin (θ := 1 / 2) hV hV0 (sub_nn h1.1) hr (by norm_num) (by norm_num) (hdis s' h1.1 h1.2) h00
      exact ⟨f, A, fun _ _ => h2⟩
    · exact ⟨0, 0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose f A hf using hex
  have hup : ∀ s' : ℝ≥0, s ≤ s' → (s' : ℝ≥0∞) < τ → ∀ z ∈ ball (q : ℂ) ρ, 0 < z.im → 0 < (f s' z).im := fun s' h1 h2 z hz hzi => by
    rw [(hf s' h1 h2).2.1 ⟨hz, hzi⟩]
    exact QuantumZipper.FwdHolo.mapsTo_fwdMap hV (sub_nn h1) ⟨hzi, fun h3 => Set.disjoint_left.1 (hdis s' h1 h2) (hρr hz) h3⟩
  have hsO : ∀ z ∈ ball (q : ℂ) ρ, 0 < z.im → Inv a s z ∈ O := fun z hz hzi => hsub z ⟨hρr hz, hzi⟩
  have hlate : ∀ᶠ s' : ℝ≥0 in tail τ, s ≤ s' ∧ (s' : ℝ≥0∞) < τ := (tail_ge hs).and (tail_lt τ)
  obtain ⟨Z, h1, h2, h3⟩ := sym_lim (F := tail τ) (f := f) (A := A) (v := v) (c := c) (G := fun z => Y (Inv a s z)) hρ0
    (hlate.mono fun s' h4 => (hf s' h4.1 h4.2).1) h.pos
    (fun z hz hzi => by
      refine (h.conv _ (hsO z hz hzi)).congr' ?_
      filter_upwards [hlate] with s' h4
      have h5 := (h.step h4.1 h4.2 (hsO z hz hzi)).2
      rw [h.map_inv hzi] at h5
      rw [(hf s' h4.1 h4.2).2.1 ⟨hz, hzi⟩, h5])
    (fun z hz z' hz' e => by
      have h4 := congrArg (fwdMap a.toDrive.realDriver s) (h.bij.injOn (hsO z hz.1 hz.2) (hsO z' hz'.1 hz'.2) e)
      rwa [h.map_inv hz.2, h.map_inv hz'.2] at h4)
    (fun z hz hzi => h.bij.mapsTo (hsO z hz hzi))
  refine ⟨ρ, Z, f, ⟨h1, fun z hz hzi => h2 ⟨hz, hzi⟩, hsO, fun s' h4 h5 =>
    ⟨sym_of_lin hρ0 (hf s' h4 h5).1 (hup s' h4 h5), fun z hz hzi => (hf s' h4 h5).2.1 ⟨hz, hzi⟩, (hf s' h4 h5).2.2⟩, h3⟩, ?_⟩
  have hqm : (q : ℂ) ∈ ball (q : ℂ) ρ := mem_ball_self hρ0
  have : (𝓝[H] (q : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot q
  refine tendsto_nhds_unique ((h1.tends hqm).mono_right nhdsWithin_le_nhds) (hv.forth.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hqm)] with z hz hzb
  exact (h2 ⟨hzb, hz⟩).symm

/-- Every point of the chart is seen. -/
theorem view (hS : Seat a O Y τ v c s q ρ Z f) {t : ℝ} (ht : (t : ℂ) ∈ ball (q : ℂ) ρ) : View a O Y s (Z t).re t := by
  have hev : ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ ball (q : ℂ) ρ ∧ 0 < z.im := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with z hz hzb using ⟨hzb, hz⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS.sym.ofReal ht]
    refine hS.sym.push ht ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hev] with z hz
    rw [hS.eq z hz.1 hz.2, h.back_eq (hS.sub z hz.1 hz.2)]
    exact (h.map_inv hz.2).symm
  · rw [← hS.sym.ofReal ht]
    refine ((hS.sym.tends ht).mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev] with z hz using hS.eq z hz.1 hz.2
  · obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 isOpen_ball _ ht
    exact ⟨r, hr, fun z hz => hS.sub z (h1 hz.1) hz.2⟩

/-- **The seen point at a later time.** -/
theorem later (hS : Seat a O Y τ v c s q ρ Z f) (hv : View a O Y s x q) (hss : s ≤ s') (hs' : (s' : ℝ≥0∞) < τ) :
    View a O Y s' x (f s' q).re := by
  have hs := (ENNReal.coe_le_coe.2 hss).trans_lt hs'
  have hqm : (q : ℂ) ∈ ball (q : ℂ) ρ := mem_ball_self hS.sym.pos
  obtain ⟨h1, h2, h3⟩ := hS.flow s' hss hs'
  have hev : ∀ᶠ z in 𝓝[H] (q : ℂ), z ∈ ball (q : ℂ) ρ ∧ 0 < z.im := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hqm)] with z hz hzb using ⟨hzb, hz⟩
  have hin : ∀ᶠ z in 𝓝[H] (q : ℂ), Inv a s' (f s' z) = Inv a s z := by
    filter_upwards [hev] with z hz
    have h4 := (h.step hss hs' (hS.sub z hz.1 hz.2)).2
    rw [h.map_inv hz.2] at h4
    rw [h2 z hz.1 hz.2, h4, h.inv_map hs' (hS.sub z hz.1 hz.2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1.ofReal hqm]
    have h4 : Tendsto (fun ζ => a.toDrive.centered s (invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝[H] (q : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hv.back, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont s.coe_nonneg (h.off s hs _ (h.back_mem hζ).1)
    refine (((h1.tends hqm).comp h4).mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [h4.eventually hev, self_mem_nhdsWithin] with ζ hζ hζ0
    show f s' _ = _
    rw [h2 _ hζ.1 hζ.2]
    exact (h.step hss hs' (h.back_mem hζ0).1).2
  · rw [← h1.ofReal hqm]
    refine h1.push hqm (hv.forth.congr' ?_)
    filter_upwards [hin] with z hz
    rw [hz]
  · have h4 : Tendsto (Inv a s') (𝓝[H] (f s' q)) (𝓟 O) := by
      refine h1.push hqm (tendsto_principal.2 ?_)
      filter_upwards [hin, hev] with z hz hz'
      rw [hz]; exact hS.sub z hz'.1 hz'.2
    rw [h1.ofReal hqm] at h4
    obtain ⟨r, hr, h5⟩ := Metric.mem_nhdsWithin_iff.1 (tendsto_principal.1 h4)
    exact ⟨r, hr, fun ζ hζ => h5 hζ⟩

omit h in
theorem near_of (hS : Seat a O Y τ v c s q ρ Z f) (hss : s ≤ s') (hs' : (s' : ℝ≥0∞) < τ) : N11_4Rnf.Near (Dr a s) (s' - s) q :=
  ⟨ρ, hS.sym.pos, fun q' hq' => ((hS.flow s' hss hs').2.2 q' (by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hq')).1⟩

end Comp

end IGBlueprint.Lib.N11_4Rnf
