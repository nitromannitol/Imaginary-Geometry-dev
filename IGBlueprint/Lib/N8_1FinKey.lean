import IGBlueprint.Lib.N8_1FinAct
import IGBlueprint.Lib.N8_1FinLim
import IGBlueprint.Lib.StrongMarkovLive

/-!
# Node 8.1: the values of a pass are continuous in the state

`val_lim`: when the states converge and are regular, and the payoffs converge along the last pieces, the
values converge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Fit Facts Hgt Trav)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- Almost every stage of a word met by a pass along `s` fits. -/
def AeFit (k : ℝ) (s : Side) : Prop :=
  ∀ w : Word, w.ready → (∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r) → ∀ᵐ a ∂stageLaw k w, Fit s w a

/-- The curve `c` finishes the pass from the state `x`. -/
def Ends (s : Side) (x : St) (c : Curve) : Prop :=
  (x.2.1.ready ∧ ∃ a, Fit s x.2.1 a ∧ a.life = ⊤ ∧ a.path = c) ∨
    (¬ x.2.1.ready ∧ sit s x.2.1 = ∅ ∧ c = alongRay s)

/-- The payoffs converge along converging states finished by the same curve. -/
def Pay (k : ℝ) (s : Side) (us : ℕ → Wall) (u : Wall) (Φs : ℕ → Curve → ℝ≥0∞) (Φ : Curve → ℝ≥0∞)
    (Gs : ℕ → Curve → Prop) (G : Curve → Prop) : Prop :=
  ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ (X : ℕ → St) (x : St) (c : Curve), Cv s X x →
    (∀ j, Inv k s (us (ns j)) (X j)) → Inv k s u x → (∀ j, Ends s (X j) c) → Ends s x c →
    (∀ j, Gs (ns j) (arcOf (X j) c)) → G (arcOf x c) →
    Tendsto (fun j => Φs (ns j) (arcOf (X j) c)) atTop (𝓝 (Φ (arcOf x c)))

variable {k : ℝ} {s : Side} {us : ℕ → Wall} {u : Wall} {Φs : ℕ → Curve → ℝ≥0∞} {Φ : Curve → ℝ≥0∞}
  {Gs : ℕ → Curve → Prop} {G : Curve → Prop}

theorem Pay.sub (h : Pay k s us u Φs Φ Gs G) {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) :
    Pay k s (us ∘ ns) u (Φs ∘ ns) Φ (Gs ∘ ns) G := fun ms hm X x c h1 h2 h3 h4 h5 h6 h7 =>
  h (ns ∘ ms) (hn.comp hm) X x c h1 h2 h3 h4 h5 h6 h7

theorem inv_act {x : St} (hx : Inv k s u x) {a : Stage} (ha : Fit s x.2.1 a) (hl : a.life ≠ ⊤) :
    Inv k s u (actS x a) := by
  obtain ⟨xa, Sa, wa, ho⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have he := ch_bk (comp_cont (ch_cont x) Sa.emb) (arcOf x a.path) (a.reword x.2.1 a.life.toNNReal)
  refine ⟨trav_congr (hx.trav.comp Sa.trav ha.simple) he, hgt_congr ?_ he, ho hx.ord⟩
  show Hgt k s u _ ((a.reword x.2.1 a.life.toNNReal).heights k)
  rw [wa]
  exact Sa.hgt hx.ord hx.trav hx.hgt ha.thin

theorem ae_fit (hF : AeFit k s) (hk : ordinary k) {x : St} (hx : Inv k s u x) (hr : x.2.1.ready) :
    ∀ᵐ c ∂chordal k x.2.1, (rdr k x.2.1 c).path = c ∧ Facts x.2.1 (rdr k x.2.1 c) ∧
      Fit s x.2.1 (rdr k x.2.1 c) := by
  obtain ⟨h1, h2, h3, -⟩ := rdr_spec hk hr
  have h4 := hF x.2.1 hr fun r hr' => hx.hgt.cum_opp hk hx.ord hr'
  rw [← h2] at h4
  filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c h5 h6 using ⟨h5.1, h5.2, h6⟩

theorem fac_pole (w v : Word) : fac w v pole = 1 := fac_of_not fun ⟨_, _, h⟩ =>
  OnePoint.coe_ne_infty _ h

theorem moving_mv {w : Word} (hw : w.ready) {T : ℕ → ℝ ≃o ℝ} (hT : ∀ y, Tendsto (T · y) atTop (𝓝 y))
    (h0 : ∀ j, T j 0 = 0) : Moving w (fun j => mvW (T j) w) ∧
      AllowedSplits k w (fun j => mvW (T j) w) := by
  refine ⟨⟨hw, fun j => (mvW_ready (h0 j) hw.1).2 hw, fun j s => mvW_snd _ _ _, fun j s i => ?_,
    fun s i => ?_⟩, ?_⟩
  · rw [mvW_position (h0 j)]
    exact ⟨fun h => by rw [h, h0 j], fun h => (T j).injective (h.trans (h0 j).symm)⟩
  · simp only [mvW_position (h0 _)]
    exact hT _
  · rintro x ⟨-, s, i, j, h1, h2, n, h3⟩
    rw [mvW_position (h0 n), mvW_position (h0 n), h1, h2] at h3
    exact absurd rfl h3

/-- **The values are continuous along regular states.** -/
theorem val_lim (hk : ordinary k) (hF : AeFit k s) {M : ℝ≥0∞} (hM : M ≠ ⊤) (n : ℕ) :
    ∀ {us : ℕ → Wall} {u : Wall} {Φs : ℕ → Curve → ℝ≥0∞} {Φ : Curve → ℝ≥0∞}
      {Gs : ℕ → Curve → Prop} {G : Curve → Prop}, Pay k s us u Φs Φ Gs G →
      (∀ j c, Φs j c ≤ M) → ∀ {X : ℕ → St} {x : St}, Cv s X x → (∀ j, Inv k s (us j) (X j)) →
      Inv k s u x → (∀ j, gd k s (Φs j) (Gs j) (fun _ => True) n (X j)) →
      gd k s Φ G (fun _ => True) n x →
      Tendsto (fun j => val k s (Φs j) n (X j)) atTop (𝓝 (val k s Φ n x)) := by
  induction n with
  | zero => intros; exact tendsto_const_nhds
  | succ n ih =>
    intro us u Φs Φ Gs G hP hΦ X x hC hX hx hgX hgx
    obtain ⟨T₀, hT₀, hw₀, -⟩ := id hC.word
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw₀.and hT₀.2)
    set sh : ℕ → ℕ := fun j => j + N with hsh
    have hsht : Tendsto sh atTop atTop := tendsto_add_atTop_nat N
    have hred : ∀ {f : ℕ → ℝ≥0∞} {l : ℝ≥0∞}, Tendsto (fun j => f (sh j)) atTop (𝓝 l) →
        Tendsto f atTop (𝓝 l) := fun {f l} h => (tendsto_add_atTop_iff_nat N).1 h
    refine hred ?_
    set w := x.2.1 with hwdef
    set T : ℕ → ℝ ≃o ℝ := fun j => T₀ (sh j) with hT
    have h0 : ∀ j, T j 0 = 0 := fun j => (hN (sh j) (Nat.le_add_left _ _)).2
    have hw : ∀ j, (X (sh j)).2.1 = mvW (T j) w := fun j => (hN (sh j) (Nat.le_add_left _ _)).1
    have hTl : ∀ y, Tendsto (T · y) atTop (𝓝 y) := fun y => (hT₀.1 y).comp hsht
    have hrj : ∀ j, (X (sh j)).2.1.ready ↔ w.ready := fun j => by
      rw [hw j]
      exact mvW_ready (h0 j) hx.ord
    by_cases hr : w.ready
    · -- an active piece
      obtain ⟨hMv, hAl⟩ := moving_mv (k := k) hr hTl h0
      obtain ⟨J, hJ, hJl⟩ := shift_coupling hk hMv hAl
      have : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
      have hfp : ∀ j p, 0 < fac w (mvW (T j) w) p := fun j p =>
        fac_pos hr.1 (hMv.2.1 j).1 (hMv.2.2.2.1 j) p
      have e1 : ∀ j, val k s (Φs (sh j)) (n + 1) (X (sh j)) =
          ∫⁻ c, outS (Φs (sh j)) (val k s (Φs (sh j)) n) (X (sh j)) (rdr k (mvW (T j) w) c)
            ∂chordal k (mvW (T j) w) := fun j => by
        rw [val, ite_eq_left ((hrj j).2 hr), hw j]
      have e2 : val k s Φ (n + 1) x = ∫⁻ c, outS Φ (val k s Φ n) x (rdr k w c) ∂chordal k w := by
        rw [val, ite_eq_left hr]
      simp only [e1, e2]
      have hgj := fun j => (hgX (sh j)).2.1 ((hrj j).2 hr)
      have hgx' := hgx.2.1 hr
      have hfj := fun j => ae_fit hF hk (hX (sh j)) ((hrj j).2 hr)
      simp only [hw] at hgj hfj
      refine coupled_limit hJ (θ := fun j => shiftC w (mvW (T j) w))
        (fun j => measurable_shiftC _ _ fun p => (hfp j p).ne') (B := fun j => Bad w (mvW (T j) w))
        (fun j p hp => hp) hJl hM (fun j c => ?_) (fun j => (hgj j).1)
        (fun j => (hfj j).and (hgj j).2) ?_
      · unfold outS
        split_ifs
        · exact hΦ _ _
        · exact val_le hk (hΦ _) _ _
      · filter_upwards [ae_fit hF hk hx hr, hgx'.2] with c hc hc2 ns hns hgs
        obtain ⟨hcp, hcF, hcf⟩ := hc
        set a := rdr k w c with ha
        set b : ℕ → Stage := fun i => rdr k (mvW (T (ns i)) w) (shiftC w (mvW (T (ns i)) w) c) with hb
        set d : ℕ → ℝ≥0 := fun i => ⟨fac w (mvW (T (ns i)) w) c.finish, (hfp _ _).le⟩ with hd
        have hd0 : ∀ i, 0 < d i := fun i => hfp _ _
        have hns' : Tendsto (fun i => sh (ns i)) atTop atTop := hsht.comp hns
        have hdl : Tendsto (fun i => (d i : ℝ)) atTop (𝓝 1) :=
          (fac_tendsto hMv.2.2.2.2 c.finish).comp hns
        have hbp : ∀ i, (b i).path = a.path.map (dilation (d i)) := fun i => by
          rw [(hgs i).1.1, hcp]
          rfl
        have hbs : ∀ i, Scaled (d i) a (b i) := fun i =>
          scaled_of_path hcF (hgs i).1.2.1 (hd0 i) (hbp i)
        by_cases hl : a.life = ⊤
        · have hbl : ∀ i, (b i).life = ⊤ := fun i => by
            rw [(hbs i).life, hl, ENNReal.mul_top (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 (hd0 i).ne'))]
          have hfin : c.finish = pole := by
            rw [← hcp]
            exact StrongMarkov.path_finish' hcf.gen hl
          have hbc : ∀ i, (b i).path = c := fun i => by
            rw [hbp i, hcp]
            show c.map (dilation (fac w (mvW (T (ns i)) w) c.finish)) = c
            rw [hfin, fac_pole, show dilation 1 = id from funext dilation_one, N1_1.map_id]
          have e3 : ∀ i, outS (Φs (sh (ns i))) (val k s (Φs (sh (ns i))) n) (X (sh (ns i))) (b i) =
              Φs (sh (ns i)) (arcOf (X (sh (ns i))) c) := fun i => by
            unfold outS
            rw [ite_eq_left (hbl i), hbc i]
          have e4 : outS Φ (val k s Φ n) x a = Φ (arcOf x c) := by
            unfold outS
            rw [ite_eq_left hl, hcp]
          rw [e4]
          refine Tendsto.congr (fun i => (e3 i).symm) ?_
          refine hP (fun i => sh (ns i)) hns' (fun i => X (sh (ns i))) x c (hC.sub hns')
            (fun i => hX _) hx (fun i => ?_) (Or.inl ⟨hr, a, hcf, hl, hcp⟩) (fun i => ?_) ?_
          · refine Or.inl ⟨(hrj _).2 hr, b i, ?_, hbl i, hbc i⟩
            rw [hw]
            exact (hgs i).1.2.2
          · have := (hgs i).2.1 (hbl i)
            rwa [show (rdr k (mvW (T (ns i)) w) (shiftC w (mvW (T (ns i)) w) c)).path = c from hbc i]
              at this
          · have := hc2.1 hl
            rwa [hcp] at this
        · have hbl : ∀ i, (b i).life ≠ ⊤ := fun i => by
            rw [(hbs i).life]
            exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hl
          have hbf : ∀ i, Fit s (X (sh (ns i))).2.1 (b i) := fun i => by
            rw [hw]
            exact (hgs i).1.2.2
          have h1 := cv_act (hC.sub hns') (fun i => (hX (sh (ns i))).trav) hx.trav hx.ord hcf hl hbf hd0
            hdl hbs hbp (fun i => by
              show fac w (mvW (T (ns i)) w) c.finish = fac w (X (sh (ns i))).2.1 a.path.finish
              rw [hw, hcp])
          have h2 := ih (hP.sub hns') (fun i => hΦ (sh (ns i))) h1
            (fun i => inv_act (hX (sh (ns i))) (hbf i) (hbl i)) (inv_act hx hcf hl)
            (fun i => (hgs i).2.2 (hbl i)) (hc2.2 hl)
          have e4 : outS Φ (val k s Φ n) x a = val k s Φ n (actS x a) := by
            unfold outS
            rw [ite_eq_right hl]
          rw [e4]
          refine h2.congr fun i => ?_
          show _ = outS _ _ _ (b i)
          unfold outS
          rw [ite_eq_right (hbl i)]
          rfl
    · -- a connector
      have hrj' : ∀ j, ¬ (X (sh j)).2.1.ready := fun j => (hrj j).not.2 hr
      have hsj : ∀ j, sit s (X (sh j)).2.1 = T j '' sit s w := fun j => by rw [hw j, sit_mv (h0 j)]
      by_cases hE : sit s w = ∅
      · have hEj : ∀ j, sit s (X (sh j)).2.1 = ∅ := fun j => by rw [hsj, hE, image_empty]
        have e2 : val k s Φ (n + 1) x = Φ (arcOf x (alongRay s)) := by
          rw [val, ite_eq_right hr, ite_eq_left hE]
        rw [e2]
        refine Tendsto.congr (f₁ := fun j => Φs (sh j) (arcOf (X (sh j)) (alongRay s))) (fun j => ?_) ?_
        · rw [val, ite_eq_right (hrj' j), ite_eq_left (hEj j)]
        · exact hP sh hsht (fun j => X (sh j)) x _ (hC.sub hsht) (fun j => hX _) hx
            (fun j => Or.inr ⟨hrj' j, hEj j, rfl⟩) (Or.inr ⟨hr, hE, rfl⟩)
            (fun j => ((hgX (sh j)).2.2 (hrj' j)).1 (hEj j)) ((hgx.2.2 hr).1 hE)
      · have hEj : ∀ j, sit s (X (sh j)).2.1 ≠ ∅ := fun j => by
          rw [hsj]
          exact fun h => hE (image_eq_empty.1 h)
        have e2 : val k s Φ (n + 1) x = val k s Φ n (conS k s x) := by
          rw [val, ite_eq_right hr, ite_eq_right hE]
        rw [e2]
        refine Tendsto.congr (f₁ := fun j => val k s (Φs (sh j)) n (conS k s (X (sh j)))) (fun j => ?_) ?_
        · rw [val, ite_eq_right (hrj' j), ite_eq_right (hEj j)]
        · exact ih (hP.sub hsht) (fun j => hΦ (sh j))
            (cv_con hk (hC.sub hsht) (fun j => hX (sh j)) hx hr hE)
            (fun j => (inv_con hk (hX (sh j)) (hrj' j) (hEj j)).2) (inv_con hk hx hr hE).2
            (fun j => ((hgX (sh j)).2.2 (hrj' j)).2 (hEj j)) ((hgx.2.2 hr).2 hE)

end IGBlueprint.Lib.N8_1Fin
