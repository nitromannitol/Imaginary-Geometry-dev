import IGBlueprint.Lib.N79_1HitHitRoot
import IGBlueprint.Lib.N79_1GivenNull
import IGBlueprint.Lib.N67_2FinWnd
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N17_2Window

/-!
# `FirstTransfer` (L2 of 79.1): from the conditional laws to the almost sure first line (igx-s3)

`FirstStart` speaks of the field of the grown cut `J` given `J`. `FirstAE` speaks of one field of `I`. A tail of line 2 of `I`
in `J` which does not start along the edge line is put into the event `BadTail`, written with the level lines of `I`, so that it
does not use the clause `follows` for the line. On a fibre `BadTail` contradicts `FirstStart`; if the event is null
measurable, it is then null.

Stated here and not proved: `ClosingUnique`, `FirstStartClosing`, `TailCovers`, `LandsFibre` and `BadNull`. Two more
hypotheses of the root are facts already proved over group L's tree: `GoodLines` (`linesGiven`) and `GoodLevel`
(`levelLines`), both from `p.good`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- What is used of the boundary map `Ψ` of the strip of `J` into the strip of `I`. `Closes I J Φ Ψ` with the reading `Φ`
gives it. -/
def Closing (I J : AnnularCut) (Ψ : ℂ → ℂ) : Prop :=
  ContinuousOn Ψ (closedStrip J.modulus) ∧ (∀ w ∈ J.openStrip, Ψ w ∈ I.openStrip ∧ I.logPoint (Ψ w) = J.logPoint w) ∧
    Tendsto Ψ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))

/-- **Stated** (no probability). There is one such map. On the open strip two of them differ by a constant multiple of
`2π i` (`logPoint_fibre`), which is `0` by the limit at the modulus; then continuity. -/
def ClosingUnique : Prop :=
  ∀ I J : AnnularCut, I.marked → J.marked → ∀ Ψ Θ : ℂ → ℂ, Closing I J Ψ → Closing I J Θ → EqOn Ψ Θ (closedStrip J.modulus)

/-- **Stated** (on fibres). `FirstStart` for every `Closing` map: by `phiBar` there is a `Φc` with `Closes`, and by
`ClosingUnique` it is `Ψ` on the closed strip, where `Easy` and `IsStoppedTail` take place. -/
def FirstStartClosing (p : PairParameters) : Prop :=
  ClosingUnique → FirstStart p → AtGrown p fun I J h _ => J.outer = I.outer → ∀ Ψ, Closing I J Ψ → Easy I J Ψ →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Ψ B C → StartsOnEdge p J (restrictField J.window h) C

/-- A tail of line 2 of `I` in `J`, cut out of one of the lines `G n h`, which does not start along the edge line. -/
def BadTail (p : PairParameters) (I : AnnularCut) (Rd : Rdr) (G : ℕ → Fld I.window → Curve) (J : AnnularCut)
    (h : Fld I.window) : Prop :=
  ∃ (Ψ : ℂ → ℂ) (C : Curve) (n : ℕ) (a b : ℝ), Closing I J Ψ ∧ Easy I J Ψ ∧ 1/((n:ℝ)+1) < I.modulus ∧ 0 ≤ a ∧ a < b ∧
    b ≤ 1 ∧ (G n h).part a b = C.map (fun q => pt (Ψ (value q))) ∧ C.Simple ∧ C.start = J.start true ∧ C.finish ∈ J.strip ∧
    C.trace ⊆ J.strip ∪ J.base ∧ ¬ StartsR p Rd J (restrictField J.window h) C

/-- **Stated** (one field, no probability). A stopped line 2 is a beginning of a level line `G n h` whose level is beyond it,
so its tail is a piece of `G n h`. -/
def TailCovers (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ (Rd : Rdr) (G : ℕ → Fld I.window → Curve) (h : Fld I.window),
    (∀ A B : Curve, I.lineBefore p h true A → I.lineBefore p h true B → A.Prefix B ∨ B.Prefix A) →
    (∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus → I.lineBefore p h true (G n h) ∧
      ∃ w : ℂ, (G n h).finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) →
    ∀ (J : AnnularCut) (Ψ : ℂ → ℂ), Closing I J Ψ → Easy I J Ψ → ∀ B C, I.lineBefore p h true B → IsStoppedTail I J Ψ B C →
      ¬ StartsR p Rd J (restrictField J.window h) C → BadTail p I Rd G J h

/-- **Stated** (on fibres). If line 1 of `I` lands then, given the cut `J`, line 1 of `J` lands. -/
def LandsFibre (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x ∈ Ioo 0 I.modulus, ∀ K : AnnularCut → Measure (Fld I.window),
    Given (I.gaussian p) (I.unselectedGrowth p x) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p x), J.marked → J.modulus = x →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ᵐ h ∂K J, Lands p I h false → Lands p J (restrictField J.window h) false

/-- **Stated** (measurability only). The bad event of the field of `I` is null measurable. -/
def BadNull (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x ∈ Ioo 0 I.modulus, ∀ (X : Set AnnularCut) (Rd : Rdr), BorelReader X Rd →
    (∀ J ∈ X, Good p J) → ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
    (∀ᵐ h ∂I.gaussian p, I.grownIn p h x (F h)) → ∀ G : ℕ → Fld I.window → Curve, (∀ n, Measurable (G n)) →
      NullMeasurableSet {h | Lands p I h false ∧ F h ∈ X ∧ BadTail p I Rd G (F h) h} (I.gaussian p)

/-- Proved over group L's tree (`QLines.gaussian_prob`, `Lib.N79_1Dkm.linesGiven`). -/
def GoodLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → IsProbabilityMeasure (I.gaussian p) ∧ I.linesGiven p

/-- Proved over group L's tree (`Lib.N79_1Dkf.levelLines` with `linesTrue`), here for line 2. -/
def GoodLevel (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus → ∃ F : Fld I.window → Curve, Measurable F ∧
    ∀ᵐ h ∂I.gaussian p, I.lineBefore p h true (F h) ∧ ∃ w : ℂ, (F h).finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)

theorem part_finish (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (c.part a b).finish = c.run b := by
  have hg : MapsTo (fun s : ℝ => a + (b - a) * s) unitInterval unitInterval := by
    intro s hs
    refine ⟨?_, ?_⟩
    · nlinarith [ha.1, hb.1, hs.1, hs.2, mul_nonneg hs.1 hb.1, mul_le_mul_of_nonneg_left hs.2 ha.1]
    · nlinarith [ha.2, hb.2, hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.2 hb.2), mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 ha.2)]
  have hc : ContinuousOn (fun s : ℝ => c.run (a + (b - a) * s)) unitInterval :=
    (IGBlueprint.Lib.N17_2Window.continuous_run c).comp_continuousOn (by fun_prop)
  show (Curve.ofFun fun s : ℝ => c.run (a + (b - a) * s)).finish = c.run b
  rw [IGBlueprint.Lib.N67_2Fin.finish_ofFun hc]
  show c.run (a + (b - a) * 1) = c.run b
  congr 1
  ring

theorem map_finish (c : Curve) {f : Sph → Sph} (hf : ContinuousOn (f ∘ c.run) unitInterval) :
    (c.map f).finish = f c.finish := by
  show (Curve.ofFun (f ∘ c.run)).finish = f c.finish
  rw [IGBlueprint.Lib.N67_2Fin.finish_ofFun hf]
  rfl

theorem part_tail (c : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (c.part 0 b).part (a / b) 1 = c.part a b := by
  have b0 : 0 < b := ha.trans_lt hab
  have hbI : b ∈ unitInterval := ⟨b0.le, hb⟩
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
  have h0 : 0 ≤ a / b := div_nonneg ha b0.le
  have h1 : a / b ≤ 1 := (div_le_one b0).2 hab.le
  have hs : a / b + (1 - a / b) * u ∈ unitInterval :=
    ⟨add_nonneg h0 (mul_nonneg (sub_nonneg.2 h1) hu.1), by nlinarith [hu.2, mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 h1)]⟩
  show (c.part 0 b).run (a / b + (1 - a / b) * u) = c.run (a + (b - a) * u)
  rw [IGBlueprint.Lib.N1_1.part_run c hbI hs]
  congr 1
  field_simp

/-- A tail of line 2 is bad only on a null set of each fibre. -/
theorem bad_fibre {p : PairParameters} {I J : AnnularCut} {Rd : Rdr} {G : ℕ → Fld I.window → Curve} {h : Fld I.window}
    (hlev : ∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus → I.lineBefore p h true (G n h) ∧
      ∃ w : ℂ, (G n h).finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1))
    (hstart : ∀ Ψ, Closing I J Ψ → Easy I J Ψ → ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Ψ B C →
      StartsOnEdge p J (restrictField J.window h) C)
    (hag : ∀ c ε : ℚ, EdgeOk p J true (c, ε, J.force) →
      Rd (c, ε) J (restrictField J.window h) = forceLine p J (restrictField J.window h) c ε) :
    ¬ BadTail p I Rd G J h := by
  rintro ⟨Ψ, C, n, a, b, hcl, heasy, hn, ha, hab, hb, heq, hsi, hst, hfin, htr, hbad⟩
  have b0 : 0 < b := ha.trans_lt hab
  have hbI : b ∈ unitInterval := ⟨b0.le, hb⟩
  have haI : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hsub : C.trace ⊆ pt '' closedStrip J.modulus := by
    intro q hq
    rcases htr hq with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩
    · have hw0 : w.re = 0 := hw
      refine ⟨w, ⟨hw0.symm.le, ?_⟩, rfl⟩
      obtain ⟨z, hz, -⟩ := hfin
      rw [hw0]
      exact (hz.1.trans hz.2).le
  have hcont : ContinuousOn ((fun q => pt (Ψ (value q))) ∘ C.run) unitInterval := by
    have hmem : ∀ u ∈ unitInterval, ∃ w ∈ closedStrip J.modulus, C.run u = pt w := by
      intro u hu
      obtain ⟨w, hw, e⟩ := hsub ⟨u, hu, rfl⟩
      exact ⟨w, hw, e.symm⟩
    have hv : ContinuousOn (fun u => value (C.run u)) unitInterval := by
      intro u hu
      obtain ⟨w, -, e⟩ := hmem u hu
      have hat : ContinuousAt value (C.run u) := e ▸ IGBlueprint.Lib.N1_1.continuousAt_value w
      exact hat.comp_continuousWithinAt (IGBlueprint.Lib.N17_2Window.continuous_run C).continuousWithinAt
    have hm : MapsTo (fun u => value (C.run u)) unitInterval (closedStrip J.modulus) := by
      intro u hu
      obtain ⟨w, hw, e⟩ := hmem u hu
      show value (C.run u) ∈ closedStrip J.modulus
      rw [e]
      exact hw
    exact OnePoint.continuous_coe.comp_continuousOn (hcl.1.comp hv hm)
  have hrun : (G n h).run b ∈ I.strip := by
    obtain ⟨z, hz, e⟩ := hfin
    rw [← part_finish (G n h) haI hbI, heq, map_finish C hcont, ← e]
    exact ⟨Ψ z, (hcl.2.1 z hz).1, rfl⟩
  have hB : I.lineBefore p h true ((G n h).part 0 b) := lineBefore_initial (hlev n hn).1 hbI b0 hrun
  have hT : IsStoppedTail I J Ψ ((G n h).part 0 b) C :=
    ⟨⟨a / b, ⟨div_nonneg ha b0.le, (div_lt_one b0).2 hab⟩, (part_tail (G n h) ha hab hb).trans heq⟩, hsi, hst, hfin, htr⟩
  obtain ⟨c, ε, β, hE, hβ0, hβ1, hs⟩ := hstart Ψ hcl heasy _ hB C hT
  exact hbad ⟨c, ε, β, hE, hβ0, hβ1, by rw [hag c ε hE]; exact hs⟩

/-- **`FirstTransfer`** from the five statements. -/
theorem firstTransfer_of_parts (p : PairParameters) (hlines : GoodLines p) (hlevel : GoodLevel p) (hU : ClosingUnique)
    (hS : FirstStartClosing p) (hC : TailCovers p) (hL : LandsFibre p) (hN : BadNull p) : FirstTransfer p := by
  intro hF X Rd hBR hAg I good x hx
  obtain ⟨hprob, lI⟩ := hlines I good
  obtain ⟨hFm, hg, K, hK, hc⟩ := lI.2.2.2.2.2 x hx
  have := hprob
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty AnnularCut := ⟨I⟩
  have hG : ∀ n : ℕ, ∃ G : Fld I.window → Curve, Measurable G ∧ (1/((n:ℝ)+1) < I.modulus → ∀ᵐ h ∂I.gaussian p,
      I.lineBefore p h true (G h) ∧ ∃ w : ℂ, (G h).finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) := by
    intro n
    by_cases hn : 1/((n:ℝ)+1) < I.modulus
    · obtain ⟨G, hm, h⟩ := hlevel I good n hn
      exact ⟨G, hm, fun _ => h⟩
    · exact ⟨fun _ => default, measurable_const, fun h => absurd h hn⟩
  choose G hGm hGae using hG
  have hall : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus →
      I.lineBefore p h true (G n h) ∧ ∃ w : ℂ, (G n h).finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1/((n:ℝ)+1) < I.modulus
    · exact (hGae n hn).mono fun h hh _ => hh
    · exact Eventually.of_forall fun h h' => absurd h' hn
  set F := I.unselectedGrowth p x with hFdef
  have nm := hN I good x hx X Rd hBR (fun J hJ => (hAg J hJ).1) F hFm hg G hGm
  have key : ∀ᵐ h ∂I.gaussian p, ¬ (Lands p I h false ∧ F h ∈ X ∧ BadTail p I Rd G (F h) h) := by
    have fibre : ∀ᵐ J ∂(I.gaussian p).map F, ∀ᵐ h ∂K J,
        ¬ (Lands p I h false ∧ F h ∈ X ∧ BadTail p I Rd G (F h) h) := by
      have prob : ∀ᵐ J ∂(I.gaussian p).map F, IsProbabilityMeasure (K J) := hK.2.2.2.1
      filter_upwards [prob, fiber_given hK, ae_given hK hg, ae_given hK hall, hc, hL I good x hx K hK,
        hS hU hF I good x hx K hK] with J hprob feq fgrow flev hlaw hland hstart
      have := hprob
      by_cases hJ : J ∈ X
      swap
      · filter_upwards [feq] with h e hbad
        exact hJ (e ▸ hbad.2.1)
      have gJ := (hAg J hJ).1
      have fib : ∀ᵐ h ∂K J, I.grownIn p h x J := by
        filter_upwards [feq, fgrow] with h e g
        rwa [e] at g
      obtain ⟨h₀, A₀, -, hc₀⟩ := fib.exists
      have houter : J.outer = I.outer := hc₀.1
      have hm : J.modulus = x := hc₀.2.2.1
      have hag : ∀ᵐ h ∂K J, ∀ c ε : ℚ, EdgeOk p J true (c, ε, J.force) →
          Rd (c, ε) J (restrictField J.window h) = forceLine p J (restrictField J.window h) c ε := by
        have h2 := (hAg J hJ).2
        rw [← hlaw.1.2] at h2
        exact ae_of_ae_map hlaw.1.1 h2
      filter_upwards [feq, fib, flev, hag, hland gJ.1 hm hlaw.1 gJ.2.1, hstart gJ.1 hm hlaw.1 gJ.2.1]
        with h e grown hlev hagh hlandh hstarth hbad
      obtain ⟨hlands, -, hb⟩ := hbad
      rw [e] at hb
      obtain ⟨A, hA, -, -, -, -, -, T, hT, hstub, halong⟩ := grown
      obtain ⟨Φ, hΦ⟩ := (grownAlong_iff _ _ _).1 halong
      exact bad_fibre hlev
        (fun Ψ hΨ hE B hB C hC => hstarth A T hA ⟨hT, hstub, halong⟩ Φ hΦ hlands (hlandh hlands) houter Ψ hΨ hE B hB C hC)
        hagh hb
    have hnm : NullMeasurableSet (Prod.snd ⁻¹' {h | Lands p I h false ∧ F h ∈ X ∧ BadTail p I Rd G (F h) h}ᶜ :
        Set (AnnularCut × Fld I.window)) ((I.gaussian p).map fun h => (F h, id h)) := by
      refine nm.compl.preimage ⟨measurable_snd, ?_⟩
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hFm.prodMk aemeasurable_id)]
      exact (Measure.map_id (μ := I.gaussian p)).le.absolutelyContinuous
    exact IGBlueprint.Lib.N79_1GivenNull.ae_of_given_null hK hnm fibre
  filter_upwards [key, hall, hg, lI.2.2.2.1] with h hkey hlev hgrown hcmp
  intro hlands J Φc cut heasy B C hB hT
  by_contra hbad
  obtain ⟨hJF, hJX, -, -, A, T, Φ, -, -, hreads, hcl⟩ := cut
  have hcon : Closing I J Φc := by
    refine ⟨hcl.cont, fun w hw => ?_, ?_⟩
    · rw [hcl.eq hw]
      exact hreads.2.1 w hw
    · exact hreads.2.2.1.congr' (eventually_nhdsWithin_of_forall fun w hw => (hcl.eq hw).symm)
  have hb := hC I good Rd G h (fun A B hA hB => hcmp true A B hA hB) hlev J Φc hcon heasy B C hB hT hbad
  have hJ' : J = F h := hJF
  exact hkey ⟨hlands, hJ' ▸ hJX, hJ' ▸ hb⟩

end IGBlueprint.Root79Line2
