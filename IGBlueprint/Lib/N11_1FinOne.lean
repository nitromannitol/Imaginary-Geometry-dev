import IGBlueprint.Lib.N11_1FinOneSeg
import IGBlueprint.S04Local
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N2_8Four
import IGBlueprint.Lib.N2_8Transfer

/-! # Node 11.1: `PhaseOne`

Two launches of one half-plane with the same field in the common coordinate have the same curve in the
common domain, when the genuine boundary points form an interval. Clause 1 of node 4.1 on the countably
many rational flared nests (`ae_seg`) and the deterministic conclusion (`follows_of`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinOne

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinWord
open IGBlueprint.Lib.N7_1N (fw)
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts
open IGBlueprint.Lib.N4_6FlaredNest (flaredNest)

variable {k : ℝ} {s : Twin} {t : Bool}

local notation "I" => unitInterval

/-! ### The deterministic conclusion -/

/-- The segments of two curves agree on all rational flared nests of the common domain. -/
def Seg (s : Twin) (k : ℝ) (t : Bool) (a b : Stage) : Prop :=
  ∀ (c m h ρ R S : ℚ) (hm : 0 ≤ (m : ℝ)) (hh : 0 < (h : ℝ)),
    (flaredNest (c : ℝ) (m : ℝ) (h : ℝ) (ρ : ℝ) (R : ℝ) (S : ℝ) hm hh).valid →
    (flaredNest (c : ℝ) (m : ℝ) (h : ℝ) (ρ : ℝ) (R : ℝ) (S : ℝ) hm hh).outer.flat ⊆ s.G →
    (lau s k t).segment (flaredNest (c : ℝ) (m : ℝ) (h : ℝ) (ρ : ℝ) (R : ℝ) (S : ℝ) hm hh) a.path =
      (lau s k (!t)).segment (flaredNest (c : ℝ) (m : ℝ) (h : ℝ) (ρ : ℝ) (R : ℝ) (S : ℝ) hm hh) b.path

theorem follows_of (hk : 0 < k) (h : s.Ok k) (hc : s.G.OrdConnected) {a b : Stage} (ha : a.generated)
    (hb : b.generated) (hai : InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) < a.life})
    (hbi : InjOn b.η {u : ℝ≥0 | (u : ℝ≥0∞) < b.life}) (hseg : Seg s k t a b) : s.follows t a b := by
  intro S hS htr
  have hac := N4_3Start.eta_continuous ha
  -- a nest around the pulled back track
  obtain ⟨K, hK, hKd, hKt⟩ := exists_compact h (isCompact_Icc.image hac) htr
  obtain ⟨l, r, hl, hr, hG, hbase⟩ := exists_lr h hc hK hKd
  obtain ⟨c, m, e, ρ, R, S', hm, he, hN, hflat, hKN⟩ := N4_6FlaredChoice.exists_rational_flared_nest hK
    (fun z hz => dom_im (hKd hz)) hl hr hbase
  have hs := hseg c m e ρ R S' hm he hN (hflat.trans hG)
  set N := flaredNest (c : ℝ) (m : ℝ) (e : ℝ) (ρ : ℝ) (R : ℝ) (S' : ℝ) hm he with hNdef
  have hA : (lau s k t).valid N := lau_valid hk h hc hN (hflat.trans hG)
  have hB : (lau s k (!t)).valid N := lau_valid hk h hc hN (hflat.trans hG)
  obtain ⟨Sa, hSa⟩ := exists_stopAt hN hA ha
  obtain ⟨Sb, hSb⟩ := exists_stopAt hN hB hb
  have hoff : ∀ u ≤ S, pt (a.η u) ∉ (lau s k t).embed '' N.inner.edge.trace := by
    rintro u hu ⟨x, hx, hxe⟩
    obtain ⟨z, hz, hze⟩ := hKt (show a.η u ∈ a.track S from ⟨u, ⟨zero_le, hu⟩, rfl⟩)
    obtain ⟨h1, h2⟩ := flared_off hm he hN (hKN hz)
    rw [← hze, ← embed_pt h (hKd hz)] at hxe
    have hxO : x ∈ closure (onSphere N.outer.inside) := by
      refine closure_inner_subset hN (frontier_subset_closure ?_)
      rw [frontier_of_valid hN.1]
      exact Or.inl hx
    exact h2 (hA.2.2.2.1 hxO (closure_inner_subset hN h1) hxe ▸ hx)
  have hlt : S < Sa := by
    by_contra hn
    rcases hSa.last with h1 | h1
    · exact hoff Sa (not_lt.1 hn) h1
    · refine absurd hS (not_lt.2 (h1.symm.le.trans ?_))
      exact_mod_cast not_lt.1 hn
  have h0a : 0 < Sa := lt_of_le_of_lt zero_le hlt
  obtain ⟨p, hp1, hp2⟩ := seg_raw hN hA ha hSa
  obtain ⟨q, hq1, hq2⟩ := seg_raw hN hB hb hSb
  have hpq : Curve.ofRaw p = Curve.ofRaw q := by rw [← hp1, ← hq1]; exact hs
  have hpi := seg_inj hai h0a hSa.le_life fun u => (hp2 u).2
  have h0b : 0 < Sb := by
    by_contra hn
    have h0 : Sb = 0 := le_antisymm (not_lt.1 hn) zero_le
    have hq0 : ∀ u, q u = q 0 := fun u => hB.2.2.2.1 (hq2 u).1 (hq2 0).1 (by
      rw [(hq2 u).2, (hq2 0).2, h0]; simp)
    have hr : range p = range q := by
      rw [← N15_3G1Cut.trace_ofRaw, ← N15_3G1Cut.trace_ofRaw, hpq]
    have hp0 : ∀ u, p u = q 0 := fun u => by
      obtain ⟨v, hv⟩ := hr ▸ mem_range_self (f := p) u
      rw [← hv, hq0]
    have h1 := hpi (show ((0 : I) : ℝ) < 1 by simp) (show ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) < 1 by
      norm_num) ((hp0 _).trans (hp0 _).symm)
    have h2 := congrArg Subtype.val h1
    norm_num at h2
  have hqi := seg_inj hbi h0b hSb.le_life fun u => (hq2 u).2
  obtain ⟨g, hg⟩ := exists_clock hpi hqi hpq
  -- the change of time
  have hSa' : (0 : ℝ) < Sa := h0a
  have hSb' : (0 : ℝ) < Sb := h0b
  let θ : ℝ≥0 → I := fun u => projIcc (0 : ℝ) 1 zero_le_one ((u : ℝ) / Sa)
  have hθ : ∀ u ≤ S, ((θ u : I) : ℝ) = u / Sa := fun u hu => by
    have h1 : (u : ℝ) ≤ Sa := le_trans (by exact_mod_cast hu) (le_of_lt (by exact_mod_cast hlt))
    have h2 : (u : ℝ) / Sa ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hSa').2 h1⟩
    show ((projIcc (0 : ℝ) 1 zero_le_one ((u : ℝ) / Sa) : I) : ℝ) = _
    rw [projIcc_of_mem _ h2]
  have hθ1 : ∀ u ≤ S, θ u < 1 := fun u hu => by
    show ((θ u : I) : ℝ) < 1
    rw [hθ u hu, div_lt_one hSa']
    exact lt_of_le_of_lt (by exact_mod_cast hu) (show (S : ℝ) < Sa by exact_mod_cast hlt)
  let φ : ℝ≥0 → ℝ≥0 := fun u => ((Sb : ℝ) * (g (θ u) : ℝ)).toNNReal
  have hφ : ∀ u, ((φ u : ℝ≥0) : ℝ) = (Sb : ℝ) * (g (θ u) : ℝ) := fun u =>
    Real.coe_toNNReal _ (mul_nonneg hSb'.le (g (θ u)).2.1)
  refine ⟨φ, ?_, fun u hu v hv huv => ?_, ?_, ?_, fun u hu => ?_⟩
  · have e1 : θ 0 = 0 := Subtype.ext (by rw [hθ 0 zero_le]; simp)
    have e2 : g 0 = 0 := g.map_bot
    show ((Sb : ℝ) * (g (θ 0) : ℝ)).toNNReal = 0
    rw [e1, e2]; simp
  · have h1 : θ u < θ v := by
      show ((θ u : I) : ℝ) < θ v
      rw [hθ u hu.2, hθ v hv.2]
      exact div_lt_div_of_pos_right (by exact_mod_cast huv) hSa'
    have h2 : ((g (θ u) : I) : ℝ) < g (θ v) := g.strictMono h1
    rw [← NNReal.coe_lt_coe, hφ, hφ]
    exact mul_lt_mul_of_pos_left h2 hSb'
  · refine Continuous.continuousOn ?_
    have h1 : Continuous θ := continuous_projIcc.comp (NNReal.continuous_coe.div_const _)
    exact continuous_real_toNNReal.comp (continuous_const.mul
      (continuous_subtype_val.comp (g.continuous.comp h1)))
  · refine lt_of_lt_of_le ?_ hSb.le_life
    have h1 : ((g (θ S) : I) : ℝ) < 1 := by
      have h2 := g.strictMono (hθ1 S le_rfl)
      rw [show g 1 = 1 from g.map_top] at h2
      exact h2
    have h3 : φ S < Sb := by
      rw [← NNReal.coe_lt_coe, hφ]
      exact mul_lt_of_lt_one_right hSb' h1
    exact_mod_cast h3
  · obtain ⟨z, hz, hpz⟩ := mem_cap hN (hflat.trans hG) (hp2 (θ u)).1
    refine ⟨z, hz, ?_, ?_⟩
    · have h1 := (hp2 (θ u)).2
      rw [hpz, embed_pt h hz, hθ u hu, mul_div_cancel₀ _ hSa'.ne', Real.toNNReal_coe] at h1
      exact OnePoint.coe_injective h1
    · have h1 := (hq2 (g (θ u))).2
      rw [← hg, hpz, embed_pt h hz] at h1
      exact OnePoint.coe_injective h1

/-! ### The probabilistic part -/

theorem ae_good (hk : ordinary k) {w : Word} (hw : w.ready) : ∀ᵐ x ∂coupled k w,
    x.1.generated ∧ InjOn x.1.η {u : ℝ≥0 | (u : ℝ≥0∞) < x.1.life} := by
  have h1 := N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hw.1)
  have h2 := N2_8Four.n2_8_of_transfer k w hk hw (N2_8Transfer.simpleTransfer hk hw)
  rw [← N15_6.coupled_fst hk.1 hw.1] at h2
  filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h2] with x h3 h4
  exact ⟨N4_6Gen.generated_of_mem h3, h4.1⟩

/-- Clause 1 of node 4.1 for the two launches on one nest. -/
theorem ae_seg (hk : 0 < k) (h : s.Ok k) (hc : s.G.OrdConnected) {J : Measure ((Stage × HField) × (Stage × HField))}
    (hJ : s.Joined k J) {N : Nest} (hN : N.valid) (hG : N.outer.flat ⊆ s.G) : ∀ᵐ p ∂J,
      (lau s k false).segment N p.1.1.path = (lau s k true).segment N p.2.1.path := by
  obtain ⟨-, G, -, hA, hB⟩ := (IGBlueprint.n4_1 k hk).1 N _ _ hN (lau_valid (t := false) hk h hc hN hG)
    (lau_valid (t := true) hk h hc hN hG) (lau_matches hk h hN hG)
  have key : ∀ t, (lau s k t).agreement N k G → ∀ᵐ x ∂coupled k (s.w t),
      G ((lau s k t).localField N k x.2) = (lau s k t).segment N x.1.path := by
    intro t ht
    have h1 : ∀ᵐ x ∂paired k (fw k (s.w t)), G ((lau s k t).localField N k x.2) =
      (lau s k t).segment N x.1 := ht.1
    rw [paired_norm hk (h.ready t).1] at h1
    exact ae_of_ae_map (N4_1.aemeasurable_pathPair hk (h.ready t).1) h1
  have h1 := ae_of_ae_map measurable_fst.aemeasurable (hJ.left.ae_le (key false hA))
  have h2 := ae_of_ae_map measurable_snd.aemeasurable (hJ.right.ae_le (key true hB))
  filter_upwards [h1, h2, hJ.same] with p e1 e2 e3
  rw [← e1, ← e2, local_eq h hN, local_eq h hN, e3]

/-- **`PhaseOne`**: agreement when the genuine boundary points form an interval. -/
theorem _root_.IGBlueprint.Lib.N11_1FinDefs.phaseOne : PhaseOne := by
  intro k s hk h hc J hJ
  have hs : ∀ᵐ p ∂J, Seg s k false p.1.1 p.2.1 := by
    unfold Seg
    simp only [ae_all_iff]
    intro c m e ρ R S hm he hN hG
    exact ae_seg hk.1 h hc hJ hN hG
  have h1 := ae_of_ae_map measurable_fst.aemeasurable (hJ.left.ae_le (ae_good hk (h.ready false)))
  have h2 := ae_of_ae_map measurable_snd.aemeasurable (hJ.right.ae_le (ae_good hk (h.ready true)))
  filter_upwards [hs, h1, h2] with p e1 e2 e3
  exact ⟨follows_of hk.1 h hc e2.1 e3.1 e2.2 e3.2 e1,
    follows_of hk.1 h hc e3.1 e2.1 e3.2 e2.2 fun c m e ρ R S hm he hN hG => (e1 c m e ρ R S hm he hN hG).symm⟩

end IGBlueprint.Lib.N11_1FinOne
