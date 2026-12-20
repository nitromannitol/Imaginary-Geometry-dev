import IGBlueprint.Lib.N1_1MoveT

/-!
# Node 1.1, item 4a: the restart key for the moves (IG.tex 306-311)

At a first-passage stop `passStop Φ ℓ` cutting at capacity `capCut Φ ℓ c` with a nonzero gap:
* `moveT_congr`, `measurable_moveT_zero`: bookkeeping for the move from `0`;
* `tail_moveT`: along a good pair the move of the restarted curve from `0` is the move of the
  joined curve from the capacity of the cut;
* **`key_move`**: every restarted law gives the event of the move after the cut the mass of the
  event of the move from `0` under `G x` (the hypothesis `hkey` of `restart_mul`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

theorem moveT_congr {E E₂ : Set Curve} {c : Curve} (h : c ∈ E) (h₂ : c ∈ E₂) (x T : ℝ) :
    moveT E x c T = moveT E₂ x c T := by
  unfold moveT goodI Near
  rw [gapR_congr h h₂, sDen_congr h h₂]

theorem measurable_moveT_zero {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) :
    Measurable (E.indicator fun c => moveT E x c 0) := by
  refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
  · have h := measurable_moveT_sub hE hd x (T := fun _ : E => (0 : ℝ)) measurable_const
    convert h using 1
    funext c
    exact indicator_of_mem c.2 _
  · have he : (Eᶜ).domRestrict (E.indicator fun c => moveT E x c 0) = fun _ => 0 := by
      funext c
      exact indicator_of_notMem c.2 _
    rw [he]
    exact measurable_const

/-- The capacity of the cut of a first-passage stop. -/
def capCut (Φ : Curve → ℝ≥0∞) (ℓ : ℝ≥0∞) (c : Curve) : ℝ :=
  capClock (cf c) (passT Φ ℓ c / (1 - passT Φ ℓ c))

section Key

variable {E E' : Set Curve} {x : ℝ} {Φ : Curve → ℝ≥0∞} {ℓ : ℝ≥0∞}

/-- **Along a good pair the move of the restarted curve is the move after the cut.** -/
theorem tail_moveT {E₂ : Set Curve} (hx : 0 < x) (hEg : ∀ c ∈ E, GoodD c)
    (hE₂g : ∀ c ∈ E₂, GoodD c) (hE'E : E' ⊆ E)
    (hpos : ∀ c ∈ E', c ∈ (passStop Φ ℓ).live → gapR E x c (capCut Φ ℓ c) ≠ 0)
    (hcut : CutAt (passStop Φ ℓ) E') {a : Curve} {U : Region} {f : SphereMap}
    (hU : IsComp (half \ a.trace) U) (hf : ChordChart f U a.finish pole) {v : ℝ} (hv0 : 0 ≤ v)
    (hfv : f (realPt v) = realPt (sSup (insert x (a.realTrace ∩ Ici 0))))
    (hmaps : MapsTo (f ∘ realPt) (Ioi v) (realPt '' Ioi (sSup (insert x (a.realTrace ∩ Ici 0)))))
    {d : Curve} (hd : d ∈ E₂) (hgp : (a, d.map f) ∈ goodPairs (passStop Φ ℓ) E') :
    0 < v ∧ moveT E₂ v d 0 = moveT E x (N1_1J.joinC (a, d.map f))
      (capCut Φ ℓ (N1_1J.joinC (a, d.map f))) := by
  set c := N1_1J.joinC (a, d.map f) with hcdef
  obtain ⟨hcE', hlive, hcut', htail⟩ := goodPairs_spec hcut hgp
  obtain ⟨τ, hτ, hcτ, hL, -⟩ := hcut c hcE' hlive
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  have hcE := hE'E hcE'
  have hgc := hEg c hcE
  have hgd := hE₂g d hd
  have ha : a = c.part 0 τ := hcut'.symm.trans hcτ
  have htail' : c.part τ 1 = d.map f := by
    rw [← after_part c hτI hL, ← hcτ]
    exact htail
  rw [ha] at hU hf hfv hmaps
  have hpre := pre_part hgc.1.1 hgc.1.2.2 hτ.1.le hτ.2
  obtain ⟨α, b, hα, hfab⟩ := hpre.chart hU hf
  have hc3 : c ∈ E ∪ E₂ := Or.inl hcE
  have hd3 : d ∈ E ∪ E₂ := Or.inr hd
  obtain ⟨hWd, hvT⟩ := tail_stage hc3 hd3 hgc hgd hτ.1 hτ.2 hα hfab hf.2.2 hf.1.2 htail' hx.le
    hfv hmaps
  set T := capClock (cf c) (τ / (1 - τ)) with hTdef
  have hT : 0 ≤ T := hgc.2.1.capClock_nonneg (div_nonneg hτ.1.le (by linarith [hτ.2]))
  have hpass : passT Φ ℓ c = τ := by
    have h1 : c.part 0 (passT Φ ℓ c) = c.part 0 τ := hcτ
    have := congrArg Lc h1
    rw [Lc_part c (passT_mem c), Lc_part c hτI] at this
    exact mul_right_cancel₀ hL.ne' this
  have hTc : capCut Φ ℓ c = T := by rw [capCut, hpass]
  have hmv := moveT_tail hT hα hWd (x := x)
  rw [← hvT, moveT_congr hd3 hd, moveT_congr hc3 hcE] at hmv
  refine ⟨?_, by rw [hTc]; exact hmv⟩
  have hg0 := hpos c hcE' hlive
  rw [hTc, gapR_congr hcE hc3] at hg0
  have hv' : v = gapR (E ∪ E₂) x c T / α := hvT
  rcases lt_or_eq_of_le hv0 with h | h
  · exact h
  · exfalso
    rw [hv'] at h
    exact hg0 ((div_eq_zero_iff.1 h.symm).resolve_right hα.ne')

/-- **The key of the restart identity for the moves.** -/
theorem key_move {G : ℝ → Measure Curve} (hx : 0 < x)
    (hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y))
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c)
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E) (hE'E : E' ⊆ E)
    (hpos : ∀ c ∈ E', c ∈ (passStop Φ ℓ).live → gapR E x c (capCut Φ ℓ c) ≠ 0)
    (hcut : CutAt (passStop Φ ℓ) E') {F : ℝ≥0∞ → ℝ} (hF : Measurable F) {A : Set ℝ}
    (hA : MeasurableSet A) {a : Curve} {U : Region} {f : SphereMap} {ν' : Measure Curve}
    (hU : IsComp (half \ a.trace) U) (hf : ChordChart f U a.finish pole) (hq : MarkQ G x a f ν')
    (hgp : ∀ᵐ d ∂ν', (a, d.map f) ∈ goodPairs (passStop Φ ℓ) E') :
    ν' {d | F (moveT E x (N1_1J.joinC (a, d.map f)) (capCut Φ ℓ (N1_1J.joinC (a, d.map f)))) ∈ A} =
      G x {c | F (moveT E x c 0) ∈ A} := by
  obtain ⟨v, ⟨hv0, hfv, hbij⟩, rfl⟩ := hq
  have := hprob v hv0
  obtain ⟨E₂, hE₂m, hE₂0, hE₂g⟩ := exists_measurable_ae (hgood v hv0)
  have hE₂ae : ∀ᵐ d ∂G v, d ∈ E₂ := mem_ae_iff.2 hE₂0
  have hall := hgp.and hE₂ae
  obtain ⟨d₀, hd₀⟩ := hall.exists
  have hv : 0 < v :=
    (tail_moveT hx hEg hE₂g hE'E hpos hcut hU hf hv0 hfv hbij.mapsTo hd₀.2 hd₀.1).1
  set k : ℝ≥0 := (v / x).toNNReal with hkdef
  have hk : 0 < k := Real.toNNReal_pos.2 (div_pos hv hx)
  have hkx : (k : ℝ) * x = v := by
    rw [hkdef, Real.coe_toNNReal _ (div_pos hv hx).le]
    field_simp
  set E₃ := E ∪ E₂ with hE₃def
  have hE₃m : MeasurableSet E₃ := hEm.union hE₂m
  have hE₃d : ∀ c ∈ E₃, IsDrivenCurve (cf c) := fun c hc => by
    rcases hc with hc | hc
    exacts [(hEg c hc).2.1, (hE₂g c hc).2.1]
  have hdk : inChart (dilation k) (G x) = G v := by rw [hdil k hk, hkx]
  have hmapm : AEMeasurable (fun c : Curve => c.map (dilation k)) (G x) :=
    N17_2Chart.aemeasurable_map isCompact_univ
      (continuous_dilation' (k := (k : ℝ)) (ne_of_gt hk)).continuousOn
      (Eventually.of_forall fun c => subset_univ _)
  have h2 : ∀ᵐ c ∂G x, c.map (dilation k) ∈ E₂ := by
    have : ∀ᵐ d ∂(G x).map (fun c : Curve => c.map (dilation k)), d ∈ E₂ := by
      have e : inChart (dilation k) (G x) = (G x).map (fun c : Curve => c.map (dilation k)) := rfl
      rw [← e, hdk]
      exact hE₂ae
    exact (ae_map_iff hmapm hE₂m).1 this
  set M := E₃.indicator fun c => moveT E₃ v c 0 with hMdef
  have hMm : Measurable M := measurable_moveT_zero hE₃m hE₃d v
  have hSm : MeasurableSet {d | F (M d) ∈ A} := (hF.comp hMm) hA
  calc G v {d | F (moveT E x (N1_1J.joinC (a, d.map f))
          (capCut Φ ℓ (N1_1J.joinC (a, d.map f)))) ∈ A}
        = G v {d | F (M d) ∈ A} := by
          refine measure_congr (eventuallyEq_set.2 ?_)
          filter_upwards [hall] with d hd
          obtain ⟨-, h⟩ := tail_moveT hx hEg hE₂g hE'E hpos hcut hU hf hv0 hfv hbij.mapsTo hd.2 hd.1
          rw [← h, hMdef, indicator_of_mem (show d ∈ E₃ from Or.inr hd.2),
            moveT_congr hd.2 (show d ∈ E₃ from Or.inr hd.2)]
      _ = G x ((fun c : Curve => c.map (dilation k)) ⁻¹' {d | F (M d) ∈ A}) := by
          rw [← hdk]
          exact Measure.map_apply_of_aemeasurable hmapm hSm
      _ = G x {c | F (moveT E x c 0) ∈ A} := by
          refine measure_congr (eventuallyEq_set.2 ?_)
          filter_upwards [hEx, h2] with c hc hc2
          have hc3 : c ∈ E₃ := Or.inl hc
          have hcd3 : c.map (dilation k) ∈ E₃ := Or.inr hc2
          simp only [mem_preimage, mem_setOf_eq]
          rw [hMdef, indicator_of_mem hcd3, ← hkx,
            moveT_map_dilation hk hc3 (hEg c hc) hcd3 (hE₂g _ hc2) x, moveT_congr hc3 hc]

end Key

end IGBlueprint.Lib.N1_1
