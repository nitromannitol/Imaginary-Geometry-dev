import IGBlueprint.Lib.N11_4RdjLaw

/-!
# Node 11.4, `JoinPart`: the three pieces together

`law_pieces`: the path up to the first `w` of the bottom box, the arc and the arrival of the redrawn chord are drawn one after
the other by the laws `fr`, `midLaw` and `arrLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w.Redrawn IGBlueprint.Lib.N11_4Rdd2

variable {J₀ J₁ : Junction} {D₀ D₁ : ℝ}

/-- The law of the arc after `u` (`midLaw`, for any chord). -/
def midL (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) (u : Curve) : Measure Curve :=
  (((sd k J₀ d₀ D₀ u).law k).restrict {y | ∃ m, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .redraw m ∧ m.Prefix y}).map (arm J₁ D₁)

/-- The law of the arrival after `u` and `m` (`arrLaw`, for any chord). -/
def arrL (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (D₀ D₁ : ℝ) (u m : Curve) : Measure Curve :=
  (box₁ J₁).outer.complete (zoomData J₁.e (h₁ J₁ D₁) (dA k J₀ J₁ d₀ D₀ D₁ u m)) k

theorem midL_eq {k : ℝ} {d₀ : ChordData} {c : Side → Curve} {K : Set (Curve × Curve)} {u : Curve}
    (t : Tested k J₀ J₁ d₀ c D₀ D₁ K u) :
    midL k J₀ J₁ d₀ c D₀ D₁ u = (((sd k J₀ d₀ D₀ u).law k).restrict {y | (u, y) ∈ K}).map (arm J₁ D₁) := by
  unfold midL
  congr 1
  refine Measure.restrict_congr_set ?_
  filter_upwards [t.ae] with y hy
  exact propext ⟨fun ⟨m, h1, h2⟩ => t.stop m y h1 h2, fun h => ⟨_, hy h, arm_prefix J₁ D₁ y⟩⟩

/-- The tip of a departure is not on the first line of the top box. -/
theorem launch_off (ok₀ : J₀.OK) (ok₁ : J₁.OK) (hbot : J₀.e = .bottom) (htop : J₁.e = .top) (hL : J₀.L = J₁.L)
    (hh : 80 * J₀.L ≤ h₀ J₀ D₀ + h₁ J₁ D₁) {u : Curve} (hu : (box₀ J₀).front u) {d : ChordData}
    (hd : d.launch = (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish) : (zoomData J₁.e (h₁ J₁ D₁) d).launch ∉ (box₁ J₁).box.v := by
  intro h
  have b0 := (ok₀.models.midBox J₀.i).box
  have b1 := (ok₁.models.midBox J₁.i).box
  have O₀ := N11_4Rdn.tubeOK_of ok₀
  have O₁ := N11_4Rdn.tubeOK_of ok₁
  set q := (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish with hq
  have e1 : dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) q ∈ (J₁.A.mid J₁.i).B.v := by
    rw [← hd, ← b1]; exact h
  have e2 : dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) q ∈ (J₀.A.mid J₀.i).B.w := by
    have h2 : (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u)).finish ∈ (box₀ J₀).box.w := by
      rw [zoom_neg_cancel]; exact hu.2.1
    have h3 : (box₀ J₀).box = (J₀.A.mid J₀.i).B := b0
    rw [← h3]
    have h4 : (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u)).finish =
        dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) q := N6_3Fin.map_finish_of (cont_zoom _ _) _
    rwa [h4] at h2
  have n1 := N11_4Rdn.band_near (e := .top) O₁.pos (O₁.area (image_mono (fun _ h => h.1) e1))
  have n0 := N11_4Rdn.band_near (e := .bottom) O₀.pos (O₀.area (image_mono (fun _ h => h.1) e2))
  rw [htop] at n1
  rw [hbot] at n0
  exact N11_4Rdn.not_both (by rw [← hL]; linarith) ((zoom_mem_near _ _ _ _).1 n0) ((zoom_mem_near _ _ _ _).1 n1)

/-- The arrival after an arc. -/
theorem arrival_step {k : ℝ} (hk : ordinary k) (E : MidChord.Ends J₀ J₁) (hbot : J₀.e = .bottom) (htop : J₁.e = .top)
    (hh : 80 * J₀.L ≤ h₀ J₀ D₀ + h₁ J₁ D₁) {d₀ : ChordData} {c : Side → Curve}
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {u : Curve}
    (ok : (xm k J₀ d₀ c D₀ D₁ u).OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hl : (sd k J₀ d₀ D₀ u).w.legal) (hf : (box₀ J₀).front u)
    {K : Set (Curve × Curve)} (mK : MeasurableSet K) (t : Tested k J₀ J₁ d₀ c D₀ D₁ K u)
    (l : Kernel Curve Curve) [IsFiniteKernel l]
    (hs : (((sd k J₀ d₀ D₀ u).law k).restrict {y | (u, y) ∈ K}).map (fun y => (arm J₁ D₁ y, tail₁ J₁ D₁ y)) =
      (((sd k J₀ d₀ D₀ u).law k).restrict {y | (u, y) ∈ K}).map (arm J₁ D₁) ⊗ₘ l) :
    ∀ᵐ m ∂midL k J₀ J₁ d₀ c D₀ D₁ u, (l m).restrict {y | (box₁ J₁).outer.follows y} = arrL k J₀ J₁ d₀ D₀ D₁ u m := by
  have hv := box_ok E.ok₁
  have good : (sd k J₀ d₀ D₀ u).good := ok.good
  have hZh : (box₁ J₁).box.v ⊆ half := fun q hq => by
    obtain ⟨z, ⟨hz, -⟩, h⟩ := hq
    exact hv.1.2.2 ⟨z, hz, h⟩
  have hgoal : (zoomData J₁.e (h₁ J₁ D₁) (sd k J₀ d₀ D₀ u)).goal ∉ (box₁ J₁).box.v := by
    have e : (sd k J₀ d₀ D₀ u).goal = pole := by
      refine Eq.trans (show _ = J₁.e.turn (pt 0) from ok.goal) ?_
      rw [htop]; exact N17_2Ends.exchange_pt_zero
    have e2 : (zoomData J₁.e (h₁ J₁ D₁) (sd k J₀ d₀ D₀ u)).goal = pole := by
      change dilation _ (sd k J₀ d₀ D₀ u).goal = pole
      rw [e]; rfl
    rw [e2]
    exact fun h => N15_1.pole_notMem_half (hZh h)
  rw [midL_eq t]
  have key := far_step hk good hl J₁.e (h₁ J₁ D₁) (v_closed hv.1) hZh
    (launch_off E.ok₀ E.ok₁ hbot htop E.scale hh hf ok.tip) hgoal (good_zoom_up good _ _) (arm J₁ D₁) id
    (meas_arm E.ok₁) measurable_id (K := {y | (u, y) ∈ K}) (measurable_prodMk_left mK)
    ((xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .redraw) (fun m hm => ⟨hm.simple, hm.finish, hm.first⟩)
    (fun m _ => arm_prefix J₁ D₁ m) t.ae
    (fun m y hm hp => ⟨t.stop m y hm hp, by
      rw [arm_of_arc (D₁ := D₁) E.ok₁ rfl hm hp, arm_of_arc (D₁ := D₁) E.ok₁ rfl hm ⟨1, I1, (seg_run m).symm⟩]⟩)
    hv.2.2.1 l hs
  refine key.mono fun m hm => hm.trans ?_
  unfold arrL dA
  rw [zoomData_cancel]
  rfl

/-- What the law of the redrawn chord gives. -/
structure Pieces (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) (K : Set (Curve × Curve))
    (md : Kernel Curve Curve) (ar : Kernel (Curve × Curve) Curve) : Prop where
  finM : IsFiniteKernel md
  finA : IsFiniteKernel ar
  measK : MeasurableSet K
  mid : ∀ᵐ u ∂fr k J₀ d₀ D₀, md u = midL k J₀ J₁ d₀ c D₀ D₁ u
  arr : ∀ᵐ u ∂fr k J₀ d₀ D₀, ∀ᵐ m ∂midL k J₀ J₁ d₀ c D₀ D₁ u, ar (u, m) = arrL k J₀ J₁ d₀ D₀ D₁ u m
  law : (fr k J₀ d₀ D₀ ⊗ₘ md) ⊗ₘ ar =
    (((d₀.law k).restrict {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent}).restrict
      {x | (piA J₀ D₀ x, piB J₀ D₀ x) ∈ K ∧ (box₁ J₁).outer.follows (tail₁ J₁ D₁ (piB J₀ D₀ x))}).map
      fun x => ((piA J₀ D₀ x, arm J₁ D₁ (piB J₀ D₀ x)), tail₁ J₁ D₁ (piB J₀ D₀ x))
  stop : ∀ᵐ x ∂d₀.law k, zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent → ∀ m,
    (xm k J₀ d₀ c D₀ D₁ (piA J₀ D₀ x)).Arc J₀ J₁ .redraw m → m.Prefix (piB J₀ D₀ x) → (piA J₀ D₀ x, piB J₀ D₀ x) ∈ K
  hit : ∀ᵐ x ∂d₀.law k, zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent → (piA J₀ D₀ x, piB J₀ D₀ x) ∈ K →
    ((zoomEnd J₁.e (h₁ J₁ D₁) (piB J₀ D₀ x)).through (box₁ J₁).box.v).finish ∈ (box₁ J₁).box.v
  two : ∀ P : Set (Curve × Curve), MeasurableSet P →
    (∀ᵐ x ∂d₀.law k, zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent → (piA J₀ D₀ x, piB J₀ D₀ x) ∈ K →
      (piA J₀ D₀ x, arm J₁ D₁ (piB J₀ D₀ x)) ∈ P) →
    ∀ᵐ u ∂fr k J₀ d₀ D₀, ∀ᵐ m ∂midL k J₀ J₁ d₀ c D₀ D₁ u, (u, m) ∈ P

/-- **The law of the three pieces.** -/
theorem law_pieces {k : ℝ} (hk : ordinary k) (E : MidChord.Ends J₀ J₁) (hbot : J₀.e = .bottom) (htop : J₁.e = .top)
    (hh : 80 * J₀.L ≤ h₀ J₀ D₀ + h₁ J₁ D₁) {d₀ : ChordData} (hd₀ : d₀.good) (hl₀ : d₀.w.legal) (hla : d₀.launch = pt 0)
    (hgo : d₀.goal = pole) {c : Side → Curve} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (S : RedrawnMiddle k J₀ J₁ d₀ c D₀ D₁ r₀ r₁ ρ N₀ B₀) :
    ∃ K md ar, Pieces k J₀ J₁ d₀ c D₀ D₁ K md ar := by
  obtain ⟨K, mK, hK⟩ := exists_tested hk E d₀ c D₀ D₁
  obtain ⟨L, hL, split, efr, after⟩ := after_dep (D₀ := D₀) hk E.ok₀ hbot hd₀ hl₀ hla hgo
  have : IsProbabilityMeasure (d₀.law k) := law_prob hk hd₀
  set μ := (d₀.law k).restrict {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent} with hμ
  have hv := box_ok E.ok₁
  have mst : MeasurableSet {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent} :=
    ((front_arcsR (box_ok E.ok₀)).meas.preimage (meas_toW (box_ok E.ok₀).1)).preimage (meas_zoom _ _)
  have ma : Measurable (piA J₀ D₀) := meas_piA E.ok₀
  have mb : Measurable (piB J₀ D₀) := meas_piB E.ok₀
  have : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  set G : Curve × Curve → Curve × Curve := fun q => (arm J₁ D₁ q.2, tail₁ J₁ D₁ q.2) with hG
  have mG : Measurable G := ((meas_arm E.ok₁).comp measurable_snd).prodMk ((meas_tail₁ E.ok₁).comp measurable_snd)
  obtain ⟨md, l, fm, fl, h1, h2⟩ := exists_second L mK mG
  have mT : MeasurableSet {y : Curve | (box₁ J₁).outer.follows y} := meas_follows hv.2.2.1
  have fml : IsFiniteMeasure (fr k J₀ d₀ D₀) := by rw [← efr]; infer_instance
  have test : ∀ᵐ u ∂fr k J₀ d₀ D₀, Tested k J₀ J₁ d₀ c D₀ D₁ K u := S.mono fun u hu => hK _ _ _ _ _ _ hu
  have emd : ∀ᵐ u ∂fr k J₀ d₀ D₀, md u = midL k J₀ J₁ d₀ c D₀ D₁ u := by
    filter_upwards [after, test] with u hu t
    rw [h1 u, midL_eq t, hu.1]
  have three' := three μ ma mb L split mK mG mT md l h2
  rw [efr] at three'
  refine ⟨K, md, l.restrict mT, fm, inferInstance, mK, emd, ?_, three', ?_, ?_, fun P mP hP => ?_⟩
  · filter_upwards [after, test, S, emd] with u hu t ok e
    have hs := h2 u
    rw [e, midL_eq t, hu.1] at hs
    have := arrival_step hk E hbot htop hh ok hu.2.1 hu.2.2 mK t (l.comap (Prod.mk u) measurable_prodMk_left) hs
    exact this
  · have t' : ∀ᵐ x ∂μ, Tested k J₀ J₁ d₀ c D₀ D₁ K (piA J₀ D₀ x) := by
      rw [← efr] at test
      exact ae_of_ae_map ma.aemeasurable test
    exact ((ae_restrict_iff' mst).1 t').mono fun x hx h m hm hp => (hx h).stop m _ hm hp
  · refine (ae_restrict_iff' mst).1 ?_
    have mQ : MeasurableSet {q : Curve × Curve | q ∈ K →
        ((zoomEnd J₁.e (h₁ J₁ D₁) q.2).through (box₁ J₁).box.v).finish ∈ (box₁ J₁).box.v} := by
      have m1 : MeasurableSet {q : Curve × Curve |
          ((zoomEnd J₁.e (h₁ J₁ D₁) q.2).through (box₁ J₁).box.v).finish ∈ (box₁ J₁).box.v} :=
        (meas_finish (v_closed hv.1)).preimage
          (((N37_3.measurable_through (v_closed hv.1)).comp (meas_zoom _ _)).comp measurable_snd)
      exact mK.imp m1
    have h3 : ∀ᵐ q ∂fr k J₀ d₀ D₀ ⊗ₘ L, q ∈ K →
        ((zoomEnd J₁.e (h₁ J₁ D₁) q.2).through (box₁ J₁).box.v).finish ∈ (box₁ J₁).box.v := by
      refine (Measure.ae_compProd_iff mQ).2 ?_
      filter_upwards [after, test] with u hu t
      rw [hu.1]
      filter_upwards [t.ae] with y hy hyK
      have a := (hy hyK).finish
      have e : zoomEnd J₁.e (h₁ J₁ D₁) (arm J₁ D₁ y) = (zoomEnd J₁.e (h₁ J₁ D₁) y).through (box₁ J₁).box.v :=
        zoom_neg_cancel _ _ _
      rw [← e]
      exact a
    rw [← efr, ← split] at h3
    exact ae_of_ae_map (ma.prodMk mb).aemeasurable h3
  · have h3 := two_ae μ ma mb L split mK mG md h1 mP ((ae_restrict_iff' mst).2 hP)
    rw [efr] at h3
    filter_upwards [h3, emd] with u hu e
    rwa [← e]

end IGBlueprint.Lib.N11_4Rdj

end
