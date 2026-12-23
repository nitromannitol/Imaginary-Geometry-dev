import IGBlueprint.Lib.N47_4FinQLmd
import IGBlueprint.Lib.N47_4FinQHol
import IGBlueprint.Lib.N47_2FinOff
import IGBlueprint.Lib.N60_4FinMod
import IGBlueprint.Lib.N74_1Circle
import IGBlueprint.Lib.N8_2FinUni

/-!
# Node 47.4: `LimitStep`

* `Lm.band`: the limit of late bands is the band of the whole path. Its complement is connected by `path_conn`.
* `of_radial`: the radial path and its late bands are as in `Lm`.
* `limitStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def mem0 mem1 fill_of ordered_of)
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)
open IGBlueprint.Lib.N4_3Rep (Phi Phi_one Phi_surj)

local notation "I" => unitInterval

variable {K : ℝ} {X : Curve} {Z : BankPair} {r : Radial}

namespace Lm

variable (h : Lm K X Z)
include h

theorem path_disc : X.trace ⊆ closure disc := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1, h.stop]; exact subset_closure zero_disc
  · obtain ⟨τ, Y, V, h3, -, y⟩ := h.late univ univ_mem t h1
    exact y.bnd.band.2.2.1 (by rw [h.band_eq y]; exact ⟨t, ⟨ht.1, h3.le⟩, rfl⟩)

theorem pole_off : pole ∉ X.trace := fun hh => N47_2Fin.pole_cdisc (h.path_disc hh)

/-- **The path does not separate the sphere.** -/
theorem conn : IsConnected X.traceᶜ := by
  refine ⟨⟨pole, h.pole_off⟩, ?_⟩
  set γ : ℝ → ℂ := fun t => value (X.run t) with hγ
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ≠ pole := fun t ht e => h.pole_off (e ▸ ⟨t, ht, rfl⟩)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, pt (γ t) = X.run t := fun t ht => N74_1Full.pt_value (hp t ht)
  have him : ∀ τ ≤ (1 : ℝ), pt '' (γ '' Icc 0 τ) = X.run '' Icc 0 τ := fun τ hτ => by
    rw [image_image]; exact image_congr fun t ht => hpt t ⟨ht.1, ht.2.trans hτ⟩
  have hc : ContinuousOn γ (Icc 0 1) := fun t ht =>
    (N8_2Fin.continuousAt_value_WS (hp t ht)).comp_continuousWithinAt (N17_2Window.continuous_run X).continuousWithinAt
  have key := path_conn hc (fun t ht e => h.zero t ht ?_) fun t ht => ?_
  · rwa [him 1 le_rfl] at key
  · rw [← hpt t ⟨ht.1, ht.2.le⟩, e, hpt 1 mem1, h.stop]
  · obtain ⟨τ, Y, V, h3, -, y⟩ := h.late univ univ_mem t ht
    refine ⟨τ, ⟨h3, y.time.2⟩, ?_⟩
    rw [him τ y.time.2.le, ← h.band_eq y]
    exact (N60_4Fin.closed_facts y.bnd.band.1).2.isPreconnected

/-- **The band of the whole path.** -/
theorem band : Z.bandLaw K X := by
  obtain ⟨e, he⟩ := h.exists_frs
  have h1 := h.closed_eq he
  have hc := N57_2Fin.band_closed Z
  have hn : IsConnected Z.closedᶜ := by rw [h1]; exact h.conn
  exact ⟨ordered_of (h.pre he) hc hn, (fill_of (h.pre he) hc hn (by rw [h1]; exact h.pole_off)).symm, by rw [h1]; exact h.path_disc, fun _ => h1.symm⟩

end Lm

/-- **The radial path and its late bands.** -/
theorem of_radial (hK : 8 ≤ K) (hr : Whole r) (hu : r.path.start ∈ unitCircle)
    (hZ : ∀ s, (Z s).Simple ∧ (Z s).start = pt 0 ∧ (Z s).finish = r.path.start ∧ (Z s).trace ⊆ closure disc)
    (hl : ∀ V ∈ 𝓝 (pt 0), ∀ t : ℝ≥0, ∃ v > t, ∃ Y : BankPair, Late K r Z Y v V) : Lm K r.path Z := by
  have htip : ∀ v, pt (r.tip v) ≠ pt 0 := fun v e => (hr.zero_mem v).2 ⟨v, ⟨zero_le, le_rfl⟩, OnePoint.coe_injective e⟩
  have hF1 : pathF r 1 = pt 0 := by simp [pathF]
  have hFl : ∀ u < (1 : ℝ), pathF r u ≠ pt 0 := fun u hu' => by unfold pathF; rw [ite_eq_left hu']; exact htip _
  have hL : 0 < Curve.clock (rawOf (pathF r)) 1 :=
    N16_1Fin.clock_of_ne hr.cont_path (s := 1) (t := 0) mem1 mem0 (by rw [hF1]; exact (hFl 0 one_pos).symm)
  have hstop : r.path.run 1 = pt 0 := by
    have h1 := run_Phi hr.cont_path hL 1
    rw [Phi_one _ hL] at h1
    exact h1.trans hF1
  have hzero : ∀ t ∈ Ico (0 : ℝ) 1, r.path.run t ≠ pt 0 := fun t ht => by
    obtain ⟨u, hu'⟩ := Phi_surj _ hL ⟨t, ht.1, ht.2.le⟩
    have h1 := run_Phi hr.cont_path hL u
    rw [hu'] at h1
    have h2 : (u : ℝ) < 1 := u.2.2.lt_of_ne fun e => by
      have h3 : u = 1 := Subtype.ext e
      rw [h3, Phi_one _ hL] at hu'
      exact ht.2.ne (congrArg Subtype.val hu').symm
    exact fun e => hFl u h2 (h1.symm.trans e)
  refine ⟨hK, fun s => (hZ s).1, fun s => (hZ s).2.1, fun s => (hZ s).2.2.1, ?_, hstop, hzero, fun V hV t ht => ?_⟩
  · rintro ⟨z, hz, e⟩
    obtain ⟨z', hz', e'⟩ := hu
    have h1 : z = z' := OnePoint.coe_injective (e.trans e'.symm)
    have h2 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have h3 : ‖z'‖ = 1 := mem_sphere_zero_iff_norm.1 hz'
    rw [h1, h3] at h2; exact lt_irrefl _ h2
  · set t' := max t 0 with ht'
    have ht1 : t' < 1 := max_lt ht one_pos
    have hAc : IsClosed (r.path.run '' Icc 0 t') := (isCompact_Icc.image (N17_2Window.continuous_run r.path)).isClosed
    have h0A : pt 0 ∉ r.path.run '' Icc 0 t' := by
      rintro ⟨x, hx, e⟩; exact hzero x ⟨hx.1, hx.2.trans_lt ht1⟩ e
    set V' : Region := V ∩ (disc ∩ (r.path.run '' Icc 0 t')ᶜ) with hV'
    have hVn : V' ∈ 𝓝 (pt 0) := inter_mem hV (inter_mem (disc_open.mem_nhds zero_disc) (hAc.isOpen_compl.mem_nhds h0A))
    have hlim : Tendsto (fun v => pt (r.tip v)) atTop (𝓝 (pt 0)) := (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp hr.lim
    obtain ⟨v₀, hv₀⟩ := eventually_atTop.1 (hlim.eventually hVn)
    obtain ⟨v, hv, Y, hY⟩ := hl V' hVn v₀
    obtain ⟨τ, hτ, e⟩ := hr.arc_path v
    have h1 : pt (r.tip v) ∈ V' := hv₀ v (le_of_lt hv)
    have hfin : (r.path.part 0 τ).finish = pt (r.tip v) := by rw [← e]; exact hr.arc_finish v
    have h2 : r.path.run τ = pt (r.tip v) := by
      rw [← hfin]
      show _ = (r.path.part 0 τ).run 1
      rw [N17_1Fin.part_run _ hτ mem1, mul_one]
    have h3 : t' < τ := not_le.1 fun hh => h1.2.2 ⟨τ, ⟨hτ.1, hh⟩, h2⟩
    have h4 : τ < 1 := hτ.2.lt_of_ne fun e' => htip v (by rw [← h2, e', hstop])
    refine ⟨τ, Y, V', (le_max_left _ _).trans_lt h3, inter_subset_left, ⟨(le_max_right _ _).trans_lt h3, h4⟩, ⟨?_, ?_, ?_, ?_⟩,
      fun _ hw => hw.2.1, hY.tail⟩
    · rw [← e]; exact hY.band
    · rw [h2]; exact hfin
    · rw [h2]; exact h1.2.1
    · rw [h2]; exact hY.meet

/-- **`LimitStep`.** -/
theorem limitStep : LimitStep := fun _ _ _ hK hr hu hZ hl =>
  have h := of_radial hK hr hu hZ hl
  ⟨h.band, h.meet⟩

end IGBlueprint.Lib.N47_4Fin
