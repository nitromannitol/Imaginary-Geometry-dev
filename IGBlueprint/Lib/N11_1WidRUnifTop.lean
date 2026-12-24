import IGBlueprint.Lib.N11_1RepNear
import IGBlueprint.Lib.N11_1WidRNear

/-! # Node 11.1 for wider gates, `Unif`: the lifts at the upper rails agree in the two experiments

In the left half of a gate both charts come from one map `ψ` into the common coordinate of `Start`, whose lifts vanish
at the genuine boundary points. So the two lifts have the same value at the upper rail. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Metric
open IGBlueprint.Lib.N11_1FinCov (box box_mono isOpen_box)
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.eq
  Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low
  Lft.mk Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos
  Rail.flip Rail.inj Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec
  Rail.recOn Rail.rf_neg Rail.rinj Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk
  Rails.rec Rails.recOn Rails.top ball_cell' ball_sub ball_wide be_lim be_rail bot_tall box_tall
  box_wide conj_low ct ct_inn deriv_turn duo_E exists_levels inn inn_box inn_convex lft_harm log_E
  lowBox low_tall mn_harm mn_rail neg_E q_box q_low rail_ne rail_ne_q real_box reg_bot reg_top
  rf_diff seg_low sp sp_acc sp_lim sp_lim' sp_mem tall top_path top_tall turn turn_box turn_diff
  turn_im turn_re turn_tall turn_turn turned_lim up_mem v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft gp_maps initial joint lf nearby_congr obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec
  Law.recOn Law.run Near Read Unif bankMatch bankMeans bank_quiet core_closure core_cont core_half
  core_zero f_cont f_nc inj_f off_zero tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep

variable {n N : ℕ} {B δ k : ℝ}

/-- The left half of a gate. -/
def Lb : Set ℂ := box (Ioo (-4) 0) 0 Hh

theorem Lb_J : Lb ⊆ box J 0 Hh := box_mono (Ioo_subset_Ioo le_rfl (by norm_num)) 0 Hh

theorem Lb_open : IsOpen Lb := isOpen_box isOpen_Ioo 0 Hh

theorem Lb_conv : Convex ℝ Lb := convex_box (convex_Ioo _ _) 0 Hh

theorem Lb_ne : (⟨-1, 1 / 2⟩ : ℂ) ∈ Lb :=
  ⟨by constructor <;> norm_num, one_half_pos, half_lt_self one_pos |>.trans_le one_le_Hh⟩

theorem Lb_nb {t : ℝ} (ht : t = 0 ∨ t = Hh) : (𝓝[Lb] (⟨-1, t⟩ : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : Lb = Ioo (-4) 0 ×ℂ Ioo 0 Hh := by
    ext w; rw [Complex.mem_reProdIm]; rfl
  rw [h1, Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo Hh_ne.symm]
  refine ⟨by constructor <;> norm_num, ?_⟩
  rcases ht with rfl | rfl
  · exact ⟨le_rfl, Hh_nonneg⟩
  · exact ⟨Hh_nonneg, le_rfl⟩

variable {C : Comparison n} {s : Twin} {mob : SphereMap}

/-- The common coordinate in the left half of a gate. -/
theorem exists_common (hC : C.valid N B δ) (hs : Starts C s mob) (i : Fin n) : ∀ z ∈ Lb,
    ∃ u ∈ IGBlueprint.H, ∀ t, s.f t u = gp (C.A t) i z := fun z hz => by
  have hv := hC.2.2.2.1
  have hzr : z ∈ rect := rect_eq ▸ Lb_J hz
  obtain ⟨w, hw, e⟩ := ((hv false).2.2.2.2.2.2 i z hzr).2 hz.1.2
  obtain ⟨v, hvh, rfl⟩ := hs.bij.surjOn hw
  obtain ⟨u, hu, rfl⟩ := hvh
  refine ⟨u, hu, fun t => pt_inj ?_⟩
  rw [hs.map t u hu, ← gate_pt (hv t) i (box_tall (Lb_J hz))]
  cases t with
  | false => exact e
  | true =>
    have e1 : (C.A true).d.f ((C.A true).core (mob (pt u))) = (C.A true).d.f ((C.A true).gate i z) := by
      have h1 : (C.A false).d.f ((C.A false).core (mob (pt u))) = (C.A true).d.f ((C.A true).core (mob (pt u))) :=
        hC.2.2.1.1 (subset_closure hw)
      rw [← h1, e]
      exact hC.2.2.2.2.1 i (withRails_eq ▸ box_tall (Lb_J hz))
    refine (hv true).1.2.1.1.2.2.1.injOn (core_half (hv true) hw) ?_ e1
    exact ((hv true).2.2.1 i).2.2.1 hzr

/-- At the rails the common coordinate tends to genuine boundary points. -/
theorem common_lim (hC : C.valid N B δ) (hs : Starts C s mob) (i : Fin n) {ψ : ℂ → ℂ}
    (hψ : ∀ z ∈ Lb, ψ z ∈ IGBlueprint.H ∧ ∀ t, s.f t (ψ z) = gp (C.A t) i z) {t : ℝ} (ht : t = 0 ∨ t = Hh)
    {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[Lb] (⟨-1, t⟩ : ℂ)) :
    ∃ x ∈ s.G, Tendsto ψ 𝒰 (𝓝[IGBlueprint.H] (x : ℂ)) := by
  have hv := (hC.2.2.2.1 false)
  set p : ℂ := ⟨-1, t⟩ with hp
  have hpJ : p.re ∈ J := by rw [mem_J]; norm_num [hp]
  have hpt : p ∈ tall := rail_tall hpJ ht
  have hL : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Lb := h𝒰 self_mem_nhdsWithin
  obtain ⟨u, -, hu⟩ := (isCompact_univ (X := Sph)).ultrafilter_le_nhds (𝒰.map fun z => pt (ψ z)) (by simp)
  have hu' : Tendsto (fun z => pt (ψ z)) (𝒰 : Filter ℂ) (𝓝 u) := hu
  have huc : u ∈ closure half :=
    mem_closure_of_tendsto hu' (by filter_upwards [hL] with z hz using mem_image_of_mem _ (hψ z hz).1)
  have h1 : Tendsto (fun z => (C.A false).core (mob (pt (ψ z)))) (𝒰 : Filter ℂ) (𝓝 ((C.A false).core (mob u))) := by
    have h2 : ContinuousOn ((C.A false).core ∘ mob) (closure half) :=
      (core_cont hv).comp hs.cont hs.bij'.mapsTo
    refine (h2 u huc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu', ?_⟩)
    filter_upwards [hL] with z hz using subset_closure (mem_image_of_mem _ (hψ z hz).1)
  have h3 : Tendsto (fun z => (C.A false).core (mob (pt (ψ z)))) (𝒰 : Filter ℂ) (𝓝 ((C.A false).gate i p)) := by
    have h4 := ((gate_cont hv i hpt).tendsto.mono_left (nhdsWithin_mono _ Lb_J)).mono_left h𝒰
    refine h4.congr' ?_
    filter_upwards [hL] with z hz
    rw [← hs.map false _ (hψ z hz).1, (hψ z hz).2 false, gate_pt hv i (box_tall (Lb_J hz))]
  have h5 : (C.A false).core (mob u) = (C.A false).gate i p := tendsto_nhds_unique h1 h3
  obtain ⟨σ, a1, a2, a3⟩ := rail_pt hv i hpJ ht
  have hnh : u ∉ half := fun hc => by
    obtain ⟨w, hw, e⟩ := core_half hv (hs.bij.mapsTo hc)
    rw [h5, a2] at e
    have e' := pt_inj (show pt w = pt _ from e)
    have h3 : (0 : ℝ) < w.im := hw
    rw [e'] at h3
    simp at h3
  have hnw : (C.A false).core (mob u) ∉ (C.A false).wall := fun hc => by
    rw [h5] at hc
    obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 hc
    by_cases hij : j = i
    · subst hij
      have h6 := (hv.2.2.1 j).2.1 hz.1 (withRails_eq ▸ hpt) e
      have h7 : z.re = 0 := hz.2
      rw [h6] at h7
      norm_num [hp] at h7
    · exact disjoint_left.1 (hv.2.2.2.1 j i hij) (mem_image_of_mem _ hz.1) (e ▸ mem_image_of_mem _ (withRails_eq ▸ hpt))
  rcases hs.gen false u ⟨huc, hnh⟩ hnw with ⟨x, hx, rfl⟩ | ⟨rfl, hpole⟩
  · refine ⟨x, hx, tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hL] with z hz using (hψ z hz).1⟩⟩
    exact pt_open.isInducing.tendsto_nhds_iff.2 hu'
  · have h6 := hpole false
    rw [h5, a2] at h6
    exact absurd h6 (OnePoint.coe_ne_infty _)

/-- **The lifts at the upper rail agree.** -/
theorem top_eq (hC : C.valid N B δ) (ho : s.Ok k) (hs : Starts C s mob) (i : Fin n) {τ : Bool → ℝ}
    (hτ : ∀ t, ∀ p : ℂ, p.re ∈ J → p.im = Hh → Tendsto (lf (C.A t) i) (𝓝[box J 0 Hh] p) (𝓝 (τ t))) :
    τ false = τ true := by
  have hv := hC.2.2.2.1
  choose! ψ hψ1 hψ2 using exists_common hC hs i
  have hψ : ∀ z ∈ Lb, ψ z ∈ IGBlueprint.H ∧ ∀ t, s.f t (ψ z) = gp (C.A t) i z := fun z hz => ⟨hψ1 z hz, hψ2 z hz⟩
  have hgd : ∀ t, DifferentiableOn ℂ (gp (C.A t) i) Lb := fun t => (gp_rail (hv t) i).diff.mono Lb_J
  have hψd : DifferentiableOn ℂ ψ Lb := by
    have h1 := inv_diff QuantumZipper.isOpen_H (ho.diff false) (ho.inj false)
    refine (h1.comp (hgd false) fun z hz => ⟨ψ z, hψ1 z hz, hψ2 z hz false⟩).congr fun z hz => ?_
    have h2 : gp (C.A false) i z ∈ s.f false '' IGBlueprint.H := ⟨ψ z, hψ1 z hz, hψ2 z hz false⟩
    refine ho.inj false (hψ1 z hz) (Function.invFunOn_mem h2) ?_
    rw [hψ2 z hz false]
    exact (Function.invFunOn_eq h2).symm
  have hψi : InjOn ψ Lb := fun z hz w hw e => by
    have h1 : gp (C.A false) i z = gp (C.A false) i w := by rw [← hψ2 z hz, ← hψ2 w hw, e]
    exact (gp_rail (hv false) i).inj (box_tall (Lb_J hz)) (box_tall (Lb_J hw)) h1
  obtain ⟨ℓ, hℓ, he⟩ := IGBlueprint.Lib.N29_5Fin.exists_log_convex Lb_conv Lb_open ⟨_, Lb_ne⟩
    (hψd.deriv Lb_open).continuousOn fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn Lb_open hψd hψi hw
  have hsh : ∀ t, ∃ c : ℝ, ∀ z ∈ Lb, lf (C.A t) i z = s.a t (ψ z) + (ℓ z).im + c := fun t => by
    have h1 : ∀ z ∈ Lb, ∃ q : ℤ, lf (C.A t) i z - (s.a t (ψ z) + (ℓ z).im) = q * (2 * Real.pi) := fun z hz => by
      have hzn := Lb_open.mem_nhds hz
      have e1 : gp (C.A t) i =ᶠ[𝓝 z] s.f t ∘ ψ := by
        filter_upwards [hzn] with w hw using (hψ2 w hw t).symm
      have a1 := (lf_spec (hv t) i).arg z (Lb_J hz)
      rw [e1.deriv_eq, deriv_comp z ((ho.diff t).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hψ1 z hz)))
        (hψd.differentiableAt hzn)] at a1
      have a2 := isArg_exp (ℓ z)
      rw [he z hz] at a2
      exact a1.int (IsArg.mul ((ho.lift t).2 _ (hψ1 z hz)) a2)
    have h2 : ContinuousOn (fun z => lf (C.A t) i z - (s.a t (ψ z) + (ℓ z).im)) Lb :=
      ((lf_spec (hv t) i).cont.mono Lb_J).sub (((ho.lift t).1.comp hψd.continuousOn hψ1).add
        (Complex.continuous_im.comp_continuousOn hℓ))
    refine ⟨lf (C.A t) i ⟨-1, 1 / 2⟩ - (s.a t (ψ ⟨-1, 1 / 2⟩) + (ℓ ⟨-1, 1 / 2⟩).im), fun z hz => ?_⟩
    have h3 := int_const Lb_conv.isPreconnected h2 h1 hz Lb_ne
    linarith
  choose c hc using hsh
  -- the limits at one point of a rail
  have key : ∀ {t : ℝ} {τ : Bool → ℝ}, (t = 0 ∨ t = Hh) →
      (∀ b, Tendsto (lf (C.A b) i) (𝓝[box J 0 Hh] (⟨-1, t⟩ : ℂ)) (𝓝 (τ b))) →
      τ false - τ true = c false - c true := fun {t τ} ht hl => by
    have hnb := Lb_nb ht
    obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (𝓝[Lb] (⟨-1, t⟩ : ℂ))
    obtain ⟨x, hx, hxl⟩ := common_lim hC hs i hψ ht h𝒰
    have hL : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Lb := h𝒰 self_mem_nhdsWithin
    have b1 := fun b => (hl b).mono_left ((nhdsWithin_mono _ Lb_J).trans' h𝒰)
    have b2 := fun b => (ho.arg b x hx).comp hxl
    have b3 : Tendsto (fun z => (s.a false (ψ z) - s.a true (ψ z)) + (c false - c true)) (𝒰 : Filter ℂ)
        (𝓝 ((0 - 0) + (c false - c true))) := ((b2 false).sub (b2 true)).add_const _
    have b4 := ((b1 false).sub (b1 true)).congr' (f₂ := fun z => (s.a false (ψ z) - s.a true (ψ z)) +
      (c false - c true)) (by filter_upwards [hL] with z hz; rw [hc false z hz, hc true z hz]; ring)
    have := tendsto_nhds_unique b4 b3
    rwa [sub_zero, zero_add] at this
  have k0 := key (t := 0) (τ := fun _ => 0) (Or.inl rfl) fun b => by
    have := (lf_spec (hv b) i).rail (-1) (by rw [mem_J]; norm_num)
    have e : ((-1 : ℝ) : ℂ) = ⟨-1, 0⟩ := by apply Complex.ext <;> simp
    rwa [e] at this
  have k1 := key (t := Hh) (τ := τ) (Or.inr rfl) fun b => hτ b _ (by rw [mem_J]; norm_num) rfl
  linarith

end IGBlueprint.Lib.Wid.N11_1RepNear
