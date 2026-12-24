import IGBlueprint.Lib.N79_1HitFirstTransferRoot

/-! # P123. Node 79.1, `FirstTransfer`: `FirstStart` for every `Closing` map

No new probability. Prove `firstStartClosing`. The words (from `FirstTransferRoot` and the modules it imports):

* `FirstStartClosing p` is `ClosingUnique → FirstStart p → AtGrown p (fun I J h _ => J.outer = I.outer → ∀ Ψ, Closing I J Ψ →
  Easy I J Ψ → ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Ψ B C → StartsOnEdge p J (restrictField J.window h) C)`.
* `FirstStart p` has the same conclusion inside `AtGrown p (fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → …)`.
* `AtGrown p P`: for `I` good, `s ∈ Ioo 0 I.modulus`, a kernel `K` of the field given the grown cut, for a.e. `J` with
  `J.marked`, `J.modulus = s`, `J.separated`, for a.e. `h ∂K J`: for all `A T` with `I.lineBefore p h false A` and
  `GrownAt I A T J` (that is `T ∈ Ioo 0 1`, `J.stub = I.stub.join (phys I (A.part 0 T))`, `I.grownAlong (A.part 0 T) J`), all `Φ`
  with `Reads I (A.part 0 T) J Φ`, if line 1 of `I` and of `J` land, then `P I J h Φ`.
* `ClosingUnique`: two `Closing I J` maps (`I`, `J` marked) are equal on `closedStrip J.modulus`.
* `Closing I J Ψ`: continuous on `closedStrip J.modulus`; on `J.openStrip` into `I.openStrip` with
  `I.logPoint (Ψ w) = J.logPoint w`; tends to `I.modulus` at `J.modulus` from inside `J.openStrip`.
* `Easy I J Ψ`: `(Ψ (J.force * I)).re = 0` and `(Ψ (J.force * I)).im ∈ Ioo I.driver (I.driver + fullTurn)`.
* `IsStoppedTail I J Ψ B C`: `∃ T₀ ∈ Ico 0 1, B.part T₀ 1 = C.map (fun q => pt (Ψ (value q)))`, `C.Simple`,
  `C.start = J.start true`, `C.finish ∈ J.strip`, `C.trace ⊆ J.strip ∪ J.base`. `J.strip` and `J.base` are the images under `pt`
  of `{re ∈ Ioo 0 J.modulus}` and `{re = 0}`.

Route: after unfolding `AtGrown` as for `FirstStart p`, build `IGBlueprint.Root79Tail.Grown I J A T Φ` (its fields: the marks and
separation of `I` and `J`; `outer` is the premise `J.outer = I.outer`; `line : IGBlueprint.QGrow.LineData I A` is
`⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩` from `hA : I.lineBefore p h false A`; time, stub and reads are `GrownAt` and `Reads`).
`IGBlueprint.Root79Tail.phiBar` (proved, imported) gives `Φc` with `Closes I J Φ Φc`. `Φc` is `Closing I J Φc`, so
`Ψ = Φc` on `closedStrip J.modulus`. `J.force * I` and the trace of `C` (inside `J.strip ∪ J.base`) lie there, so `Easy` and
`IsStoppedTail` pass from `Ψ` to `Φc`; apply `FirstStart p`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

theorem firstStartClosing (p : IGBlueprint.PairParameters) (hp : p.good) : FirstStartClosing p := by
  intro hU hF
  try unfold FirstStart at hF
  try unfold ClosingUnique at hU
  try unfold AtGrown at hF ⊢
  try unfold Closing at hU ⊢
  try unfold Easy IsStoppedTail at hF ⊢
  intro I hI s hs K hK
  filter_upwards [hF I hI s hs K hK] with J hJ hJm hJs hJlaw hJsep
  filter_upwards [hJ hJm hJs hJlaw hJsep] with h hh A T hA hG Φ hR hL1 hL2 hout Ψ hΨ hE B hB C hC
  have hIm : I.marked := hI.1
  have hIsep : I.separated := hI.2.1
  have hGr : Root79Tail.Grown I J A T Φ :=
    Root79Tail.Grown.mk hIm hIsep hJm hJsep hout ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ hG.1 hG.2.1 hR
  obtain ⟨Φc, hc⟩ := Root79Tail.phiBar I J A T Φ hGr
  have hcl : ContinuousOn Φc (Root79Tail.closedStrip J.modulus) ∧
      (∀ w ∈ J.openStrip, Φc w ∈ I.openStrip ∧ I.logPoint (Φc w) = J.logPoint w) ∧
      Filter.Tendsto Φc (nhdsWithin (↑J.modulus) J.openStrip) (nhds ↑I.modulus) := by
    -- `Φc` is continuous on the closed strip and agrees with `Φ` on the open strip, where `Φ`
    -- has the mapping property and the limit at the outer edge required of a closing map.
    have hc' := hc
    obtain ⟨hc1, hc2, -, -, -, -⟩ := hc'
    refine ⟨hc1, fun w hw => ?_, ?_⟩
    · rw [hc2 hw]
      exact hR.2.1 w hw
    · exact hR.2.2.1.congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun w hw => (hc2 hw).symm))
  have heq : Set.EqOn Ψ Φc (Root79Tail.closedStrip J.modulus) := hU I J hIm hJm Ψ Φc hΨ hcl
  have hm0 : (0 : ℝ) ≤ J.modulus := by rw [hJs]; exact hs.1.le
  -- The point `J.force * I` lies on the left edge of the closed strip.
  have hfp : Ψ (↑J.force * Complex.I) = Φc (↑J.force * Complex.I) := by
    apply heq
    show (↑J.force * Complex.I : ℂ).re ∈ Set.Icc 0 J.modulus
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero]
    exact ⟨le_refl 0, hm0⟩
  have hE' : (Φc (↑J.force * Complex.I)).re = 0 ∧ FirstTurn I J Φc := by
    refine ⟨hfp ▸ hE.1, ?_⟩
    have h2 := hE.2
    unfold FirstTurn at h2 ⊢
    rw [← hfp]
    exact h2
  -- Every value of the running parametrisation of a curve lies on its trace.
  have hmem : ∀ t, C.run t ∈ C.trace := by
    intro t
    by_cases ht : t ∈ unitInterval
    · exact ⟨t, ht, rfl⟩
    · by_cases ht0 : t < 0
      · refine ⟨0, unitInterval.zero_mem, ?_⟩
        unfold Curve.run
        rw [dif_pos unitInterval.zero_mem, dif_neg ht, if_pos ht0]
        rfl
      · refine ⟨1, unitInterval.one_mem, ?_⟩
        unfold Curve.run
        rw [dif_pos unitInterval.one_mem, dif_neg ht, if_neg ht0]
        rfl
  -- The two maps agree on the trace of `C`, which lies in the closed strip.
  have hmap : C.map (fun q => pt (Ψ (value q))) = C.map (fun q => pt (Φc (value q))) := by
    unfold Curve.map
    congr 1
    funext t
    have hq := hC.2.2.2.2 (hmem t)
    unfold AnnularCut.strip AnnularCut.base at hq
    show pt (Ψ (value (C.run t))) = pt (Φc (value (C.run t)))
    rcases hq with ⟨z, hz, hzq⟩ | ⟨z, hz, hzq⟩
    · rw [← hzq]
      show pt (Ψ z) = pt (Φc z)
      rw [heq (show z.re ∈ Set.Icc 0 J.modulus from ⟨hz.1.le, hz.2.le⟩)]
    · rw [← hzq]
      show pt (Ψ z) = pt (Φc z)
      have hz' : z.re = 0 := hz
      rw [heq (show z.re ∈ Set.Icc 0 J.modulus from ⟨hz'.symm.le, hz' ▸ hm0⟩)]
  obtain ⟨⟨T₀, hT₀, hBC⟩, hrest⟩ := hC
  exact hh A T hA hG Φ hR hL1 hL2 Φc hc hE' B hB C ⟨⟨T₀, hT₀, hBC.trans hmap⟩, hrest⟩

end IGBlueprint.Root79Line2

