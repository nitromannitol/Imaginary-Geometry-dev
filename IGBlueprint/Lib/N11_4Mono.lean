import IGBlueprint.Lib.N11_4GateDefs

/-!
# Node 11.4: one set of constants for the three stroke comparisons

Each of the departure, middle and arrival comparisons gives its own bounds `(N, B, δ, H)`, and the
stroke (`Stroke.ValidW`) asks for one. Every condition is weaker for larger `N`, `B`, `H` and
smaller `δ > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

theorem clearW_mono {g : Gate} {d : ChordData} {δ δ' : ℝ} (h : δ' ≤ δ) (hc : clearW g d δ) :
    clearW g d δ' := by
  obtain ⟨a, b, c, e, x, hx, hd, hr⟩ := hc
  exact ⟨a, b, c, e, x, ⟨(min_le_min_right 1 h).trans hx.1, hx.2⟩, hd, h.trans hr⟩

theorem partition_validW_mono {n : ℕ} {P : Partition n} {N N' : ℕ} {B B' δ δ' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hδ : δ' ≤ δ) (h : Partition.validW P N B δ) : Partition.validW P N' B' δ' := by
  obtain ⟨g, bd, cl, rest⟩ := h
  exact ⟨g, fun s => ⟨(bd s).1.trans hN, fun r hr => ((bd s).2 r hr).trans hB⟩,
    fun i => clearW_mono hδ (cl i), rest⟩

theorem validW_mono {n : ℕ} {C : Comparison n} {N N' : ℕ} {B B' δ δ' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hδ : δ' ≤ δ) (h : Comparison.validW C N B δ) : Comparison.validW C N' B' δ' := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨a, b, c, fun t => partition_validW_mono hN hB hδ (d t), e⟩

theorem bands_mono {n : ℕ} {C : Comparison n} {H H' : ℝ} (hH : H ≤ H') (h : C.bands H) :
    C.bands H' := fun i => (h i).trans hH

theorem room_mono {T : Tube} {d : ChordData} {r : Side → ℝ} {δ δ' : ℝ} (hδ : δ' ≤ δ)
    (h : T.room d r δ) : T.room d r δ' := by
  obtain ⟨b, hb, hw, c, a, hc, ha, hm⟩ := h
  refine ⟨b, hb, fun s x hx => ⟨fun h1 => (hw s x hx).1 ?_, fun h1 => (hw s x hx).2 ?_⟩,
    c, a, hc, ha, fun i hi z hz y hy => hm i hi z hz ⟨?_, hy.2⟩⟩
  · exact h1.trans_le (mul_le_mul_of_nonneg_right hδ hb.le)
  · exact h1.trans_le (mul_le_mul_of_nonneg_right hδ hx)
  · exact lt_of_lt_of_le (show sdist z y < δ' from hy.1) hδ

theorem beyond_mono {T : Tube} {d : ChordData} {r : Side → ℝ} {δ δ' : ℝ} {c : Curve} (hδ : δ' ≤ δ)
    (h : T.beyond d r δ c) : T.beyond d r δ' c :=
  fun a t ha hc => room_mono hδ (h a t ha hc)

theorem openRoute_mono {F : BoxData} {A : Comparison 1} {r : Side → ℝ} {δ δ' : ℝ} {c : Curve}
    (hδ : δ' ≤ δ) (h : F.openRoute A r δ c) : F.openRoute A r δ' c :=
  fun u hu hc => beyond_mono hδ (h u hu hc)

theorem changes_mono {F : BoxData} {a : ChordData} {r : Side → ℝ} {δ δ' : ℝ} (h0 : 0 < δ')
    (hδ : δ' ≤ δ) (h : F.changes a r δ) : F.changes a r δ' := by
  obtain ⟨hg, b, hb, hz⟩ := h
  refine ⟨hg, b, fun s => ⟨⟨hδ.trans (hb s).1.1, (hb s).1.2.trans (inv_anti₀ h0 hδ)⟩, (hb s).2⟩,
    fun c hc hs hz1 hz2 s => ?_⟩
  refine (hz c hc hs hz1 hz2 s).mono_right fun y hy => ?_
  exact lt_of_lt_of_le (show sdist _ y < δ' from hy) hδ

theorem departureW_mono {F : BoxData} {A : Comparison 1} {r : Side → ℝ} {N N' : ℕ}
    {B B' δ δ' H H' : ℝ} (hN : N ≤ N') (hB : B ≤ B') (h0 : 0 < δ') (hδ : δ' ≤ δ) (hH : H ≤ H')
    (h : departureW F A r N B δ H) : departureW F A r N' B' δ' H' := by
  obtain ⟨hv, hb, hs, hl, hc, hsm, E, ev, eb, e1, e2, e3⟩ := h
  exact ⟨validW_mono hN hB hδ hv, bands_mono hH hb, hs, hl, changes_mono h0 hδ hc,
    fun c h1 h2 => beyond_mono hδ (hsm c h1 h2), E, validW_mono hN hB hδ ev, bands_mono hH eb,
    e1, e2, e3⟩

theorem arrivalW_mono {F : BoxData} {A : Comparison 2} {r : Side → ℝ} {N N' : ℕ}
    {B B' δ δ' H H' : ℝ} (hN : N ≤ N') (hB : B ≤ B') (hδ : δ' ≤ δ) (hH : H ≤ H')
    (h : arrivalW F A r N B δ H) : arrivalW F A r N' B' δ' H' := by
  obtain ⟨hv, hb, rest⟩ := h
  exact ⟨validW_mono hN hB hδ hv, bands_mono hH hb, rest⟩

theorem boxValid_mono {F : BoxData} {N N' : ℕ} {H H' : ℝ} (hN : N ≤ N') (hH : H ≤ H')
    (h : F.valid N H) : F.valid N' H' := by
  obtain ⟨a, b, c, d, e, f, rest⟩ := h
  have hb : band 0 H ⊆ band 0 H' := by
    intro p hp
    refine ⟨fun hh => hp.1 ?_, fun hl => hp.2 ?_⟩
    · exact hh.imp_right fun x => ⟨x.1, lt_of_le_of_lt (by linarith) x.2⟩
    · exact hl.imp_right fun x => ⟨x.1, lt_of_lt_of_le x.2 (by linarith)⟩
  exact ⟨a, b.trans hb, c, d.trans hN, e, f.trans hN, rest⟩

end IGBlueprint.Lib.N11_4
