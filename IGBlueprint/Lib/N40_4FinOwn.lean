import IGBlueprint.Lib.N40_4FinTip
import IGBlueprint.Lib.N40_1FinRep
import IGBlueprint.Lib.N43_5FinInF
import IGBlueprint.Lib.N42_4FinSwo

/-!
# Node 40.4: the invariant of the own state

`Ow k g c G B`: the chart `G` of the state `c`, its field as the field `g` read in this chart, and the derivative argument `-B`.
`Tlw c G B I Z W J Z'`: the part of the crossing `Z` on the times `J`, read in the chart of `c`, is the path `Z'`, with the
relation `Tl` of the charts. Both go on at a cut of the strand (`Ow.cut`, `Tlw.cut`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N42_1Fin (Conf Reg)
open IGBlueprint.Lib.StrongMarkov (GoodSt)

variable {k : ℝ} {g : HField} {c c' : SwitchState} {G : ℂ → ℂ} {B : ℂ → ℝ} {a : Stage} {w : Word} {t : ℝ≥0}
  {I J : Set ℝ} {Z Z' Z'' : ℝ → ℂ} {W : ℝ≥0 → ℝ} {τ : ℝ}

structure Ow (k : ℝ) (g : HField) (c : SwitchState) (G : ℂ → ℂ) (B : ℂ → ℝ) : Prop where
  conf : Conf G
  f : ∀ z ∈ H, c.chart (pt z) = pt (G z)
  h : c.h = pullAdd hWin G (fun z => chi k * B z) g
  cont : ContinuousOn B H
  lif : IGBlueprint.Lift H G fun z => -B z

theorem lg_lift (h : Reg w a) (t : ℝ≥0) : IGBlueprint.Lift H (a.unzip t) fun z => -lg a t z :=
  N43_5Fin.lift_unzip h.drv h.drv0 t.coe_nonneg

theorem Ow.start (k : ℝ) (b : Steps) (g : HField) : Ow k g (SwitchState.start k b 0 g) id fun _ => 0 := by
  refine ⟨⟨differentiableOn_id, fun _ _ _ _ h => h, fun _ h => h⟩, fun z _ => ?_, ?_, continuousOn_const, continuousOn_const, fun z hz => ?_⟩
  · show pt (z + ((0 : ℝ) : ℂ)) = pt z
    rw [Complex.ofReal_zero, add_zero]
  · show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) g = _
    simp only [Complex.ofReal_zero, add_zero, mul_zero]; rfl
  · refine ⟨by simp, ?_⟩
    simp [cis]

/-- **The invariant at a cut of the strand.** -/
theorem Ow.cut (h : Ow k g c G B) (hr : Reg w a) (ht : (t : ℝ≥0∞) ≤ a.life) (h1 : c'.chart = c.chart ∘ a.zipChart t)
    (h2 : c'.h = a.active k c.h t) : Ow k g c' (G ∘ a.unzip t) fun z => B (a.unzip t z) + lg a t z := by
  have hc := N40_1Fin.conf_unzip hr ht
  have hl := lg_lift hr t
  refine ⟨N40_1Fin.conf_comp h.conf hc, fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [h1]
    show c.chart (a.zipChart t (pt z)) = _
    rw [(hr.unzip ht).1 z hz, h.f _ (hc.maps hz)]; rfl
  · rw [h2, N40_1Fin.active_eq, h.h, h.conf.pullAdd_comp (a := fun z => chi k * B z) hc (continuousOn_const.mul h.cont) (N40_1Fin.cont_ad hr t)]
    refine N42_1Fin.pullAdd_congr (fun z _ => rfl) (fun z _ => ?_) g
    show chi k * B (a.unzip t z) + chi k * lg a t z = _
    ring
  · refine (h.cont.comp hc.hol.continuousOn hc.maps).add ?_
    exact hl.1.neg.congr fun z _ => (neg_neg _).symm
  · have := N6_4Fin.lift_comp QuantumZipper.isOpen_H h.conf.hol hc.hol hc.maps h.lif hl
    refine ⟨this.1.congr fun z _ => by ring, fun z hz => ?_⟩
    have e : (fun z => -(B (a.unzip t z) + lg a t z)) = fun z => -B (a.unzip t z) + -lg a t z := by
      funext z; ring
    rw [e]
    exact this.2 z hz

/-- The driver of an injective path is unique. -/
theorem driver_unique {X : HalfPath} {W W' : ℝ≥0 → ℝ} (ha : X.valid) (hi : Function.Injective X.η) (h : X.driven W) (h' : X.driven W')
    (t : ℝ≥0) : W t = W' t := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · rw [h.1, h'.1]
  obtain ⟨c, C⟩ := exists_rdr ha hi h t
  obtain ⟨e, E⟩ := exists_rdr ha hi h' t
  have hs := ((n29_3 X ha).2.2.2.2.2.2.2 hi).1
  have h0 : 0 < X.cap t := by rw [← (n29_3 X ha).2.1]; exact hs ht
  have hc : ∀ {c : Stage} {W : ℝ≥0 → ℝ}, Rdr X W t c → InjOn c.η (Icc 0 (X.cap t)) := by
    intro c W C u hu v hv e
    have hsur : ∀ u ∈ Icc 0 (X.cap t), ∃ r ≤ t, X.cap r = u := fun u hu => by
      obtain ⟨r, hr, e⟩ := intermediate_value_Icc (zero_le (a := t)) (n29_3 X ha).2.2.1.continuousOn
        (show u ∈ Icc (X.cap 0) (X.cap t) from ⟨by rw [(n29_3 X ha).2.1]; exact hu.1, hu.2⟩)
      exact ⟨r, hr.2, e⟩
    obtain ⟨r, hr, rfl⟩ := hsur u hu
    obtain ⟨r', hr', rfl⟩ := hsur v hv
    rw [C.η r hr, C.η r' hr'] at e
    rw [hi e]
  have := (same_past C.good E.good h0 h0 (hc C) (hc E) (by rw [C.track ha hi le_rfl, E.track ha hi le_rfl])
    (by rw [C.η t le_rfl, E.η t le_rfl])).2.1 ⟨(X.cap t).coe_nonneg, le_rfl⟩
  rwa [C.drv le_rfl, E.drv le_rfl] at this

/-- The part of a crossing in the chart of the state. -/
structure Tlw (c : SwitchState) (G : ℂ → ℂ) (B : ℂ → ℝ) (I : Set ℝ) (Z : ℝ → ℂ) (W : ℝ≥0 → ℝ) (J : Set ℝ) (Z' : ℝ → ℂ) : Prop where
  run : Run J Z'
  zip : ∀ s ∈ J, c.chart (pt (Z' s)) = pt (Z s)
  up : ∀ s ∈ J, Z s ∈ H → Z' s ∈ H
  rel : ∀ s ∈ J, ∀ W', (runPath J Z').driven W' → Tl (runPath I Z) (ck I Z s).toNNReal (runPath J Z') (ck J Z' s).toNNReal G B
    (W (ck I Z s).toNNReal - W' (ck J Z' s).toNNReal)

theorem Tlw.start (k : ℝ) (b : Steps) (g : HField) (hR : Run I Z) (hW : (runPath I Z).driven W) :
    Tlw (SwitchState.start k b 0 g) id (fun _ => 0) I Z W I Z := by
  refine ⟨hR, fun s _ => ?_, fun s _ h => h, fun s hs W' hW' => ?_⟩
  · show pt (Z s + ((0 : ℝ) : ℂ)) = _
    rw [Complex.ofReal_zero, add_zero]
  · have e : W' (ck I Z s).toNNReal = W (ck I Z s).toNNReal := driver_unique (run_valid hR) (run_inj hR) hW' hW _
    rw [e, sub_self]
    exact Tl.refl _ _

theorem exists_driver (hR : Run I Z) : ∃ W, (runPath I Z).driven W :=
  ((n29_3 _ (run_valid hR)).2.2.2.2.2.2.2 (run_inj hR)).2

/-- A regular stage up to a time as a stage of infinite lifetime. -/
theorem reg_full (h : Reg w a) : ∃ b ∈ GoodSt, b.W = a.W ∧ ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life → b.η u = a.η u :=
  (N8_2Fin.Pre.mk h.gen (h.inj.mono fun u (hu : (u : ℝ≥0∞) < a.life) => le_of_lt hu) h.fr.1 h.zero fun t ht => (h.fr.2.2.2 t ht).1).exists_full

/-- **The tail after a cut of the strand.** -/
theorem Tlw.cut (h : Tlw c G B I Z W J Z') (hr : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hτ : τ ∈ J)
    (hp : a.η '' Icc 0 t = (runPath J Z').η '' Icc 0 (ck J Z' τ).toNNReal) (htip : a.η t = Z' τ)
    (h1 : c'.chart = c.chart ∘ a.zipChart t) :
    ∃ Z'', Tlw c' (G ∘ a.unzip t) (fun z => B (a.unzip t z) + lg a t z) I Z W (J ∩ Ioi τ) Z'' := by
  obtain ⟨b, hb, hbW, hbη⟩ := reg_full hr
  obtain ⟨W', hW'⟩ := exists_driver h.run
  have hle : ∀ u ∈ Icc 0 t, (u : ℝ≥0∞) ≤ a.life := fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans ht
  have hz : b.zipChart t = a.zipChart t := N8_2Fin.zip_W hbW t
  have hu : b.unzip t = a.unzip t := by unfold Stage.unzip Drive.realDriver; rw [hbW]
  have hl : lg b t = lg a t := by unfold lg; rw [hu]; unfold Drive.realDriver; rw [hbW]
  have C : Cut J Z' W' τ b t := ⟨h.run, hW', hτ, hb, ht0, fun u hu v hv e => by
    rw [hbη u (hle u hu), hbη v (hle v hv)] at e
    exact hr.inj (hle u hu) (hle v hv) e, by rw [← hp]; exact image_congr fun u hu => hbη u (hle u hu), by
    rw [hbη t ht, htip]⟩
  obtain ⟨Z'', H''⟩ := C.tail
  refine ⟨Z'', Tail.run C H'', fun s hs => ?_, fun s hs hZ => Tail.up C H'' hs (h.up s hs.1 hZ), fun s hs W'' hW'' => ?_⟩
  · rw [h1]
    show c.chart (a.zipChart t (pt (Z'' s))) = _
    rw [← hz, H''.zip s hs, h.zip s hs.1]
  · have k1 := (h.rel s hs.1 W' hW').comp (Tail.rel C H'' hW'' hs)
    rw [hu, hl] at k1
    have e : W' (ck J Z' s).toNNReal - W'' (ck (J ∩ Ioi τ) Z'' s).toNNReal + (W (ck I Z s).toNNReal - W' (ck J Z' s).toNNReal) =
      W (ck I Z s).toNNReal - W'' (ck (J ∩ Ioi τ) Z'' s).toNNReal := by ring
    rw [e] at k1
    exact k1

end IGBlueprint.Lib.N40_4Fin
