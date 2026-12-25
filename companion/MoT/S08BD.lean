import MoT.S08BA
import MoT.S08BC
import MoT.S08GA
import MoT.S08AC

/-!
# Piece 8b, part D: the charts of the component

`chart_bij`: a strip chart of an excursion is onto its component. `chart_of_map`: a conformal map of the strip onto the component with the
right ends is a strip chart, because it is a translate of the one of part C. `inside_out`: the component is outside every hull before `v₁`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric Bornology IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull)
open scoped NNReal Real

namespace MoT.S08B
open Anc8 S08A S08E

/-- A conformal map of the strip with boundary limits on a Jordan curve is onto the inside. -/
theorem image_jordan {f : ℂ → ℂ} {J : Set ℂ} (hJ : IsJordanCurve J) (hLim : LimIn f J) (hfd : DifferentiableOn ℂ f S) (hfi : InjOn f S) :
    f '' S = jordanIn J := by
  have ho : IsOpen (f '' S) := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_S hfd hfi
  have hcl := hLim.closure_sub hfd.continuousOn
  have hb := hLim.bounded hfd.continuousOn
  have hfr : frontier (f '' S) ⊆ J := by
    rw [ho.frontier_eq]; rintro w ⟨h1, h2⟩; exact (hcl h1).resolve_left h2
  have key : ∀ {A : Set ℂ}, IsPreconnected A → Disjoint A J → (A ∩ f '' S).Nonempty → A ⊆ f '' S := fun hA hd hn =>
    N29_8Lens.sub_of_frontier hA hn (hd.mono_right hfr)
  have d1 : Disjoint (jordanIn J) J := disjoint_left.2 fun w hw hwJ => hw.1 hwJ
  have d2 : Disjoint (jordanOut J) J := disjoint_left.2 fun w hw hwJ => by
    have h1 : w ∈ Jᶜ := by rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut]; exact Or.inr hw
    exact h1 hwJ
  have hout : Disjoint (f '' S) (jordanOut J) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    rintro ⟨w, hw, hw'⟩
    exact (InteractingSLE.WangWu.JordanSides hJ).2.2.2.2.2.2.1
      (hb.subset (key (InteractingSLE.WangWu.isPreconnected_jordanOut hJ) d2 ⟨w, hw', hw⟩))
  have hin : f '' S ⊆ jordanIn J := by
    intro w hw
    by_cases hwJ : w ∈ J
    · obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 (InteractingSLE.WangWu.mem_closure_jordanOut hJ hwJ) _ ho hw
      exact absurd hp' (disjoint_left.1 hout hp)
    · have h1 : w ∈ Jᶜ := hwJ
      rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut] at h1
      exact h1.resolve_right (disjoint_left.1 hout hw)
  obtain ⟨w, hw⟩ : (f '' S).Nonempty := ⟨_, mem_image_of_mem f (mid_mem 0)⟩
  exact Subset.antisymm hin (key (InteractingSLE.WangWu.isPreconnected_jordanIn hJ) d1 ⟨w, hin hw, hw⟩)

theorem add_mem_S {z : ℂ} (c : ℝ) (hz : z ∈ S) : z + c ∈ S := by
  rw [mem_S] at hz ⊢; simpa using hz

theorem tendsto_add_edge (r y₀ c : ℝ) : Tendsto (fun z : ℂ => z + c) (edge r y₀) (edge (r + c) y₀) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, (mem_of_superset (S_mem_edge _ _) fun z hz => add_mem_S c hz)⟩
  have h1 : Tendsto (fun z : ℂ => z + c) (𝓝 ((r : ℂ) + y₀ * Complex.I)) (𝓝 ((r : ℂ) + y₀ * Complex.I + c)) :=
    (continuous_id.add continuous_const).tendsto _
  rw [show ((r + c : ℝ) : ℂ) + y₀ * Complex.I = (r : ℂ) + y₀ * Complex.I + c by push_cast; ring]
  exact h1.mono_left nhdsWithin_le_nhds

theorem tendsto_add_neg (c : ℝ) : Tendsto (fun z : ℂ => z + c) endNeg endNeg := fun A hA => by
  obtain ⟨M, hM⟩ := mem_endNeg.1 hA
  exact mem_endNeg.2 ⟨M - c, fun z hz => hM ⟨by have : z.re ≤ M - c := hz.1; show (z + c).re ≤ M; simp; linarith, add_mem_S c hz.2⟩⟩

theorem tendsto_add_pos (c : ℝ) : Tendsto (fun z : ℂ => z + c) endPos endPos := fun A hA => by
  obtain ⟨M, hM⟩ := mem_endPos.1 hA
  exact mem_endPos.2 ⟨M - c, fun z hz => hM ⟨by have : M - c ≤ z.re := hz.1; show M ≤ (z + c).re; simp; linarith, add_mem_S c hz.2⟩⟩

variable {a : Stage} {T : ℝ≥0}

section Gap
variable (h : Chord a) (g : ArcGap a T) {ψ : ℂ → ℂ} {x y : ℝ → ℝ}
include h

theorem run_time (hc : ArcChart g ψ x y) (r : ℝ) : ∃ t ∈ Ioo g.1.1 g.1.2, x t = r := by
  obtain ⟨t, ht, rfl⟩ : r ∈ x '' Ioo (g.1.1 : ℝ) g.1.2 := hc.run.onto ▸ mem_univ r
  exact ⟨⟨t, (NNReal.coe_nonneg _).trans ht.1.le⟩, ⟨ht.1, ht.2⟩, rfl⟩

theorem chart_lim (hc : ArcChart g ψ x y) : LimIn ψ g.loop := by
  have hpq := gap_lt g h
  refine ⟨fun r => ?_, fun r => ?_, ⟨_, Or.inr ⟨g.q, right_mem_Icc.2 hpq.le, rfl⟩, hc.neg⟩, ⟨_, Or.inr ⟨g.p, left_mem_Icc.2 hpq.le, rfl⟩, hc.pos⟩⟩
  · obtain ⟨t, ht, rfl⟩ := run_time h g hc r
    exact ⟨_, Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩, hc.low t ht⟩
  · exact ⟨_, Or.inr ⟨y r, Ioo_subset_Icc_self (hc.onto ▸ mem_range_self r), rfl⟩, hc.up r⟩

/-- **A strip chart is onto the component.** -/
theorem chart_bij (hc : ArcChart g ψ x y) : BijOn ψ S g.inside := by
  have h1 : ψ '' S = g.inside := image_jordan (jordan_loop h g) (chart_lim h g hc) hc.conf.diff hc.conf.inj
  exact h1 ▸ hc.conf.inj.bijOn_image

theorem inside_H : g.inside ⊆ QuantumZipper.H := fun z hz => by
  obtain ⟨w, -, he⟩ := isComp_inside h g
  rw [he] at hz
  exact (connectedComponentIn_subset _ _ hz).1

/-- **The component is outside every hull before the closing time.** -/
theorem inside_out {v : ℝ≥0} (hv : v < g.1.2) : g.inside ⊆ QuantumZipper.H \ fwdHull a.realDriver v := by
  intro z hz
  refine ⟨inside_H h g hz, fun hzK => ?_⟩
  have hK := hull_eq h v
  rw [hK] at hzK
  have hJ := jordan_loop h g
  have hsub : g.inside ⊆ H \ a.track v := fun w hw => ⟨inside_H h g hw, fun hwt => by
    obtain ⟨u, hu, rfl⟩ := hwt
    obtain ⟨w', -, he⟩ := isComp_inside h g
    rw [he] at hw
    exact (connectedComponentIn_subset _ _ hw).2 ⟨u, ⟨bot_le, hu.2.trans (hv.le.trans g.2.2)⟩, rfl⟩⟩
  have hbd : IsBounded (connectedComponentIn (H \ a.track v) z) := by
    rcases hzK.2 with h1 | h1
    · exact absurd ((isCompact_track h).isClosed.closure_eq ▸ h1) (hsub hz).2
    · rwa [(isCompact_track h).isClosed.closure_eq] at h1
  have hin : g.inside ⊆ connectedComponentIn (H \ a.track v) z :=
    (InteractingSLE.WangWu.isPreconnected_jordanIn hJ).subset_connectedComponentIn hz hsub
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hv g.2.1.lt)
  have ht : t ∈ Ioo g.1.1 g.1.2 := ⟨(le_max_right _ _).trans_lt ht1, ht2⟩
  have htH : a.η t ∈ H := lt_of_le_of_ne (h.im_nonneg t) fun e' => g.2.1.empty t ht ((mem_zeros h).2 e'.symm)
  have hfr : a.η t ∈ closure g.inside := InteractingSLE.WangWu.mem_closure_jordanIn hJ (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
  have hno := later_free h hbd t
  have ho : IsOpen (connectedComponentIn (H \ a.track v) z) :=
    (QuantumZipper.isOpen_H.sdiff (isCompact_track h).isClosed).connectedComponentIn
  obtain ⟨s, hs, hst⟩ := frontier_comp h ⟨z, hsub hz, rfl⟩ (ho.frontier_eq ▸ ⟨closure_mono hin hfr, hno⟩) htH
  exact absurd ((le_max_left _ _).trans_lt ht1) (not_lt.2 (h.inj hst ▸ hs.2))

theorem shift_chart (hc : ArcChart g ψ x y) (c : ℝ) : ArcChart g (fun z => ψ (z + c)) (fun t => x t - c) (fun r => y (r + c)) where
  conf := ⟨hc.conf.diff.comp (by fun_prop) fun z hz => add_mem_S c hz,
    fun z hz w hw e => add_right_cancel (hc.conf.inj (add_mem_S c hz) (add_mem_S c hw) e), fun z hz => hc.conf.maps (add_mem_S c hz)⟩
  run := ⟨fun s hs t ht hst => sub_lt_sub_right (hc.run.anti hs ht hst) c, hc.run.cont.sub continuousOn_const, by
    refine eq_univ_of_forall fun r => ?_
    obtain ⟨t, ht, e⟩ : r + c ∈ x '' Ioo (g.1.1 : ℝ) g.1.2 := hc.run.onto ▸ mem_univ _
    exact ⟨t, ht, by show x t - c = r; rw [e]; ring⟩⟩
  low v hv := (hc.low v hv).comp (by simpa using tendsto_add_edge (x v - c) 0 c)
  anti r s hrs := hc.anti (by linarith)
  cont := hc.cont.comp (by fun_prop)
  onto := by
    rw [← hc.onto]
    refine Subset.antisymm (range_subset_iff.2 fun r => mem_range_self _) (range_subset_iff.2 fun r => ⟨r - c, by simp⟩)
  up r := (hc.up (r + c)).comp (tendsto_add_edge r π c)
  neg := hc.neg.comp (tendsto_add_neg c)
  pos := hc.pos.comp (tendsto_add_pos c)

/-- The inverse of a chart goes to an end of the strip at the end point. -/
theorem inv_end (hc : ArcChart g ψ x y) {G : ℂ → ℂ} (hG : ∀ w ∈ g.inside, G w ∈ S ∧ ψ (G w) = w) :
    Tendsto G (𝓝 (g.q : ℂ) ⊓ 𝓟 g.inside) endNeg ∧ Tendsto G (𝓝 (g.p : ℂ) ⊓ 𝓟 g.inside) endPos := by
  have hpq := gap_lt g h
  have key : ∀ (c : ℝ) (𝒰 : Ultrafilter ℂ), c ∉ Ioo g.p g.q → (∀ t ∈ Ioo g.1.1 g.1.2, a.η t ≠ c) → (𝒰 : Filter ℂ) ≤ 𝓝 (c : ℂ) ⊓ 𝓟 g.inside →
      (Tendsto G 𝒰 endNeg ∧ (c : ℂ) = g.q) ∨ (Tendsto G 𝒰 endPos ∧ (c : ℂ) = g.p) := by
    intro c 𝒰 hcI hcη hle
    have hin : g.inside ∈ (𝒰 : Filter ℂ) := le_principal_iff.1 (hle.trans inf_le_right)
    have hid : Tendsto (fun w => ψ (G w)) 𝒰 (𝓝 (c : ℂ)) :=
      Tendsto.congr' (mem_of_superset hin fun w hw => (hG w hw).2.symm) (tendsto_id.mono_left (hle.trans inf_le_left))
    have hS : S ∈ Ultrafilter.map G 𝒰 := Ultrafilter.mem_map.2 (mem_of_superset hin fun w hw => (hG w hw).1)
    have hu : ∀ {l : Filter ℂ} {d : ℂ}, ((Ultrafilter.map G 𝒰 : Ultrafilter ℂ) : Filter ℂ) ≤ l → Tendsto ψ l (𝓝 d) → (c : ℂ) = d :=
      fun hl hd => tendsto_nhds_unique hid (hd.comp hl)
    rcases strip_ultra (Ultrafilter.map G 𝒰) hS with ⟨z, hz, h1⟩ | ⟨r, h1 | h1⟩ | h1 | h1
    · have e := hu h1 (hc.conf.diff.continuousOn.continuousAt (isOpen_S.mem_nhds hz)).tendsto
      have h2 : 0 < (ψ z).im := hc.conf.maps hz
      rw [← e, Complex.ofReal_im] at h2
      exact absurd h2 (lt_irrefl _)
    · obtain ⟨t, ht, rfl⟩ := run_time h g hc r
      exact absurd (hu h1 (hc.low t ht)).symm (hcη t ht)
    · have e := Complex.ofReal_injective (hu h1 (hc.up r))
      exact absurd (hc.onto ▸ mem_range_self r) (e ▸ hcI)
    · exact Or.inl ⟨h1, hu h1 hc.neg⟩
    · exact Or.inr ⟨h1, hu h1 hc.pos⟩
  have hη : ∀ (c : ℝ), ∀ t ∈ Ioo g.1.1 g.1.2, a.η t ≠ c := fun c t ht e =>
    g.2.1.empty t ht ((mem_zeros h).2 (by rw [e]; simp))
  constructor
  · refine (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 hle => ?_
    rcases key g.q 𝒰 (fun h1 => lt_irrefl _ h1.2) (hη _) hle with h1 | h1
    · exact h1.1
    · exact absurd (Complex.ofReal_injective h1.2) hpq.ne'
  · refine (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 hle => ?_
    rcases key g.p 𝒰 (fun h1 => lt_irrefl _ h1.1) (hη _) hle with h1 | h1
    · exact absurd (Complex.ofReal_injective h1.2) hpq.ne
    · exact h1.1

/-- **Every conformal map onto the component with the right ends is a strip chart.** -/
theorem chart_of_map (hd : DifferentiableOn ℂ ψ S) (hb : BijOn ψ S g.inside) (h0 : Tendsto ψ endNeg (𝓝 (g.q : ℂ)))
    (h1 : Tendsto ψ endPos (𝓝 (g.p : ℂ))) : ∃ x y, ArcChart g ψ x y := by
  obtain ⟨F, x, y, hc⟩ := exists_arcChart h g
  have hF := chart_bij h g hc
  have hG : ∀ w ∈ g.inside, Function.invFunOn F S w ∈ S ∧ F (Function.invFunOn F S w) = w := fun w hw =>
    ⟨Function.invFunOn_mem (hF.surjOn hw), Function.invFunOn_eq (hF.surjOn hw)⟩
  obtain ⟨g0, g1⟩ := inv_end h g hc hG
  obtain ⟨c, hcc⟩ := S08G.translate_of_charts hc.conf.diff hF hd hb hG g0 g1 h0 h1
  have hs := shift_chart h g hc c
  have e : ∀ {l : Filter ℂ} {d : ℂ}, S ∈ l → Tendsto (fun z => F (z + c)) l (𝓝 d) → Tendsto ψ l (𝓝 d) := fun hl ht =>
    ht.congr' (mem_of_superset hl fun z hz => (hcc z hz).symm)
  exact ⟨_, _, ⟨⟨hd, hb.injOn, fun z hz => inside_H h g (hb.mapsTo hz)⟩, hs.run, fun v hv => e (S_mem_edge _ _) (hs.low v hv), hs.anti, hs.cont,
    hs.onto, fun r => e (S_mem_edge _ _) (hs.up r), h0, h1⟩⟩

end Gap
end MoT.S08B
