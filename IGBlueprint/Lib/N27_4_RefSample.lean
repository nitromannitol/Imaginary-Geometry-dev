import IGBlueprint.Lib.N27_4RefData
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4_PostRead
import IGBlueprint.Lib.N27_4_TipCoord

/-!
# Node 27.4: one sample of the reference pair

`RefSample` collects the almost sure facts about one sample of the reference pair in terms of the
receiver and the incoming curve. The chart of the corridor and the visible receiver of a sample are
determined by the path of the receiver and the stopped incoming curve
(`RefSample.chart_eq`, `RefSample.receiver_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

/-- The stopping time of the receiver. -/
def refTimeX (e : Side) (t_L t_R : ℚ) : ℝ≥0 := (((e.select t_R t_L : ℚ)) : ℝ).toNNReal

/-- The stopping time of the incoming curve. -/
def refTimeY (e : Side) (t_L t_R : ℚ) : ℝ≥0 := (((e.select t_L t_R : ℚ)) : ℝ).toNNReal

/-- The hull of the two stopped curves. -/
def refHull (A B : Stage) (sx sy : ℝ≥0) : Set ℂ := fillH (Restart.prefixSet A.η sx B.η sy)

/-- The launch of a stopped curve in the corridor chart. -/
def refLaunch (k d : ℝ) (e : Side) (S : Stage) (s : ℝ≥0) (f F : ℂ → ℂ) (α : ℂ → ℝ) (x : ℝ) :
    Launch := postCutLaunch (e.select (refWordR k d) (refWordL k d)) S s f F α x

structure RefSample {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (sx sy : ℝ≥0) (f : ℂ → ℂ) (α : ℂ → ℝ) (A B : Stage) (Y : Curve × Curve) : Prop where
  receiver : InnerStage A
  incoming : InnerStage B
  tip_x : A.η sx ∉ B.track sy
  tip_y : B.η sy ∉ A.track sx
  hull : IsHPHull (refHull A B sx sy)
  diff : DifferentiableOn ℂ f IGBlueprint.H
  bij : BijOn f IGBlueprint.H (IGBlueprint.H \ refHull A B sx sy)
  lift : Lift IGBlueprint.H f α
  arg : ∀ w ∈ IGBlueprint.H, α w = -(Restart.canonDerivLog (refHull A B sx sy) (f w)).im
  affine : ∃ c b : ℝ, 0 < c ∧
    ∀ w ∈ IGBlueprint.H, ConformalImage.mapOut (refHull A B sx sy) (f w) = (c : ℂ) * w + (b : ℂ)
  ext : ∃ F : ℂ → ℂ, ContinuousOn F Hbar ∧ EqOn F f IGBlueprint.H ∧
    F (g.x : ℂ) = A.η sx ∧ F (g.y : ℂ) = B.η sy ∧
    (refLaunch k (e.sign * g.height k) e A sx f F α g.x).valid p.nx.toNest ∧
    (refLaunch k (e.sign * g.height k) e.opp B sy f F α g.y).valid p.ny.toNest ∧
    Y.1 = ((refLaunch k (e.sign * g.height k) e A sx f F α g.x).segment p.nx.toNest
      (A.liftedFuture sx)).map (translate g.x) ∧
    Y.2 = ((refLaunch k (e.sign * g.height k) e.opp B sy f F α g.y).segment p.ny.toNest
      (B.liftedFuture sy)).map (translate g.y)

/-- The reference pair gives such a sample almost surely on the corridor event. -/
theorem ae_refSample {δ_col k : ℝ} {e : Side} {g : GatePair} (hg : g.ordered k e)
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve} {t_L t_R : ℚ}
    {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (h1 : RefGeom k e g t_L t_R E f₀ a₀ uL_of uR_of) (h2 : RefGraph k e g p Ψ t_L t_R E f₀ a₀) :
    ∀ᵐ h ∂refLaw k e g E, RefSample k e g p (refTimeX e t_L t_R) (refTimeY e t_L t_R) (f₀ h)
      (a₀ h) (refReceiver k e g h) (refIncoming k e g h) (Ψ (refVisible k e g p f₀ a₀ h)) := by
  have hxy := hg.2.1
  unfold RefGeom at h1
  unfold RefGraph at h2
  unfold refLaw
  filter_upwards [h1, h2] with h h1 h2
  cases e with
  | right =>
    have hx : g.x < g.y := by
      have h3 : 0 < (1 : ℝ) * (g.y - g.x) := hxy
      linarith
    obtain ⟨hact, hB, hu, hm, hd, hb, hl, ha, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7,
      -, -⟩ := h1
    obtain ⟨F, hF, hFf, hx1, hy1, hvx, hvy, hY1, hY2⟩ := h2
    exact {
      receiver := ⟨a1, a2, a3, a4, a5, a6, a7⟩
      incoming := ⟨b1, b2, b3, b4, b5, b6, b7⟩
      tip_x := hact.2.2.2.2.1
      tip_y := hact.2.2.2.2.2.1
      hull := hB
      diff := hd
      bij := hb
      lift := hl
      arg := ha
      affine := ⟨(uR_of h - uL_of h) / (g.y - g.x),
        uL_of h - ((uR_of h - uL_of h) / (g.y - g.x)) * g.x,
        div_pos (sub_pos.2 hu) (sub_pos.2 hx), hm⟩
      ext := ⟨F, hF, hFf, hx1, hy1, hvx, hvy, hY1, hY2⟩ }
  | left =>
    have hx : g.y < g.x := by
      have h3 : 0 < (-1 : ℝ) * (g.y - g.x) := hxy
      linarith
    obtain ⟨hact, hB, hu, hm, hd, hb, hl, ha, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7,
      -, -⟩ := h1
    obtain ⟨F, hF, hFf, hx1, hy1, hvx, hvy, hY1, hY2⟩ := h2
    have hc := fillH_prefixSet_comm
      (N62_4.uniformStageGraph ((k, refWordL k (Side.left.sign * g.height k)), h)).η
      (N62_4.uniformStageGraph ((k, refWordR k (Side.left.sign * g.height k)),
        shift h (-(Side.left.sign * g.height k)))).η (t_L : ℝ).toNNReal (t_R : ℝ).toNNReal
    exact {
      receiver := ⟨b1, b2, b3, b4, b5, b6, b7⟩
      incoming := ⟨a1, a2, a3, a4, a5, a6, a7⟩
      tip_x := hact.2.2.2.2.2.1
      tip_y := hact.2.2.2.2.1
      hull := (congrArg IsHPHull hc).mp hB
      diff := hd
      bij := (congrArg (fun B => BijOn (f₀ h) IGBlueprint.H (IGBlueprint.H \ B)) hc).mp hb
      lift := hl
      arg := (congrArg (fun B => ∀ w ∈ IGBlueprint.H,
        a₀ h w = -(Restart.canonDerivLog B (f₀ h w)).im) hc).mp ha
      affine := ⟨(uR_of h - uL_of h) / (g.x - g.y),
        uL_of h - ((uR_of h - uL_of h) / (g.x - g.y)) * g.y,
        div_pos (sub_pos.2 hu) (sub_pos.2 hx),
        (congrArg (fun B => ∀ w ∈ IGBlueprint.H, ConformalImage.mapOut B (f₀ h w) =
          (((uR_of h - uL_of h) / (g.x - g.y) : ℝ) : ℂ) * w +
            ((uL_of h - ((uR_of h - uL_of h) / (g.x - g.y)) * g.y : ℝ) : ℂ)) hc).mp hm⟩
      ext := ⟨F, hF, hFf, hx1, hy1, hvx, hvy, hY1, hY2⟩ }

theorem postCutEmbed_congr {a a' : Stage} (hη : a.η = a'.η) (hW : a.W = a'.W) {F F' : ℂ → ℂ}
    (h : EqOn F F' Hbar) (s : ℝ≥0) (x : ℝ) :
    EqOn (postCutEmbed a s F x) (postCutEmbed a' s F' x) (closure half) := by
  have ht : a.track s = a'.track s := by
    unfold Stage.track
    rw [hη]
  have hadd : ∀ z ∈ Hbar, z + (x : ℂ) ∈ Hbar := fun z hz => by
    have h1 : 0 ≤ z.im := hz
    change 0 ≤ (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact h1
  intro q hq
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hz : z ∈ Hbar := N1_1.mem_closure_half hq
    have e1 : F (z + (x : ℂ)) = F' (z + (x : ℂ)) := h (hadd z hz)
    have e2 : (limUnder (𝓝[QuantumZipper.H] z) fun w =>
          ConformalImage.mapOut (fillH (a.track s)) (F (w + (x : ℂ))) - (a.W s : ℂ)) =
        limUnder (𝓝[QuantumZipper.H] z) fun w =>
          ConformalImage.mapOut (fillH (a'.track s)) (F' (w + (x : ℂ))) - (a'.W s : ℂ) := by
      refine congrArg lim (Filter.map_congr (eventually_mem_nhdsWithin.mono fun w hw => ?_))
      change ConformalImage.mapOut (fillH (a.track s)) (F (w + (x : ℂ))) - (a.W s : ℂ) =
        ConformalImage.mapOut (fillH (a'.track s)) (F' (w + (x : ℂ))) - (a'.W s : ℂ)
      rw [ht, hW, h (hadd w (QuantumZipper.H_subset_Hbar hw))]
    change (if z = 0 then pt 0
        else if F (z + (x : ℂ)) ∈ QuantumZipper.H \ fillH (a.track s) then
          pt (ConformalImage.mapOut (fillH (a.track s)) (F (z + (x : ℂ))) - (a.W s : ℂ))
        else pt (limUnder (𝓝[QuantumZipper.H] z) fun w =>
          ConformalImage.mapOut (fillH (a.track s)) (F (w + (x : ℂ))) - (a.W s : ℂ))) =
      (if z = 0 then pt 0
        else if F' (z + (x : ℂ)) ∈ QuantumZipper.H \ fillH (a'.track s) then
          pt (ConformalImage.mapOut (fillH (a'.track s)) (F' (z + (x : ℂ))) - (a'.W s : ℂ))
        else pt (limUnder (𝓝[QuantumZipper.H] z) fun w =>
          ConformalImage.mapOut (fillH (a'.track s)) (F' (w + (x : ℂ))) - (a'.W s : ℂ)))
    rw [e2, e1, ht, hW]

theorem closure_outer_subset {N : Nest} (hN : N.valid) :
    closure (onSphere N.outer.inside) ⊆ closure half := by
  refine closure_mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, N4_1.inside_le_hWin hN.2.2.1 hz, rfl⟩

theorem visibleRead_of {S : Stage} {s : ℝ≥0} {x : ℝ} {f F : ℂ → ℂ} {c : Curve} {τ : ℝ → ℝ}
    (hFf : EqOn F f IGBlueprint.H) (h0 : c.start = realPt x)
    (hm : MapsTo c.run (Ioc 0 1) half) (hτc : ContinuousOn τ (Icc 0 1))
    (hτm : StrictMonoOn τ (Icc 0 1)) (hτi : MapsTo τ (Icc 0 1) (Ioo 0 1))
    (hτ0 : τ 0 = StrongMarkov.cl S s)
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, pt (F (value (c.run u))) = S.path.run (τ u)) :
    VisibleRead f S s (fun u => value (c.run u)) τ := by
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, c.run u = pt z := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · refine ⟨(x : ℂ), ?_⟩
      rw [← h]
      exact h0
    · obtain ⟨z, -, hz⟩ := hm ⟨h, hu.2⟩
      exact ⟨z, hz.symm⟩
  have hmem : MapsTo (fun u => value (c.run u)) (Ioc 0 1) QuantumZipper.H := fun u hu => by
    obtain ⟨z, hz, he⟩ := hm hu
    change value (c.run u) ∈ QuantumZipper.H
    rw [← he]
    exact hz
  refine ⟨hmem, fun u hu => ?_, hτc, hτm, hτi, hτ0, fun u hu => ?_⟩
  · obtain ⟨z, hz⟩ := hfin u hu
    have h1 : ContinuousAt value (c.run u) := by
      rw [hz]
      exact N1_1.continuousAt_value z
    exact ContinuousAt.comp_continuousWithinAt (f := c.run) (g := value) h1
      (N17_2Window.continuous_run c).continuousWithinAt
  · rw [← hFf (hmem hu)]
    exact hr u ⟨hu.1.le, hu.2⟩

namespace RefSample

variable {δ_col k : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col} {sx sy : ℝ≥0}
  {f f' : ℂ → ℂ} {α α' : ℂ → ℝ} {A A' B B' : Stage} {Y Y' : Curve × Curve}

/-- The visible receiver read on the receiver. -/
theorem read_x (h : RefSample k e g p sx sy f α A B Y) (hsx : 0 < sx) :
    Y.1.Simple ∧ Y.1.start = realPt g.x ∧ MapsTo Y.1.run (Ioc 0 1) half ∧
      ∃ τ : ℝ → ℝ, VisibleRead f A sx (fun u => value (Y.1.run u)) τ := by
  obtain ⟨F, hF, hFf, hx1, -, hvx, -, hY1, -⟩ := h.ext
  have hsub : fillH (A.track sx) ⊆ refHull A B sx sy := fillH_mono fun _ hz => Or.inl hz
  obtain ⟨hs, h0, hm, τ, hτc, hτm, hτi, hτ0, hτr⟩ := post_read h.receiver hsx hsub h.bij.mapsTo
    h.bij.injOn hFf hF hx1 p.nx.toNest_valid hvx hY1
  exact ⟨hs, h0, hm, τ, visibleRead_of hFf h0 hm hτc hτm hτi hτ0 hτr⟩

/-- The visible incoming curve read on the incoming curve. -/
theorem read_y (h : RefSample k e g p sx sy f α A B Y) (hsy : 0 < sy) :
    Y.2.Simple ∧ Y.2.start = realPt g.y ∧ MapsTo Y.2.run (Ioc 0 1) half ∧
      ∃ τ : ℝ → ℝ, VisibleRead f B sy (fun u => value (Y.2.run u)) τ := by
  obtain ⟨F, hF, hFf, -, hy1, -, hvy, -, hY2⟩ := h.ext
  have hsub : fillH (B.track sy) ⊆ refHull A B sx sy := fillH_mono fun _ hz => Or.inr hz
  obtain ⟨hs, h0, hm, τ, hτc, hτm, hτi, hτ0, hτr⟩ := post_read h.incoming hsy hsub h.bij.mapsTo
    h.bij.injOn hFf hF hy1 p.ny.toNest_valid hvy hY2
  exact ⟨hs, h0, hm, τ, visibleRead_of hFf h0 hm hτc hτm hτi hτ0 hτr⟩

/-- Two samples with the same receiver path and the same stopped incoming curve have the same
corridor chart, the same lift and the same visible receiver. -/
theorem chart_eq (h : RefSample k e g p sx sy f α A B Y) (h' : RefSample k e g p sx sy f' α' A' B' Y')
    (hsx : 0 < sx) (hsy : 0 < sy) (hxy : g.x ≠ g.y) (hA : A.path = A'.path)
    (hB : B.track sy = B'.track sy) (hb : B.η sy = B'.η sy) :
    EqOn f f' IGBlueprint.H ∧ EqOn α α' IGBlueprint.H ∧ Y.1 = Y'.1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id h.receiver
  obtain ⟨a1', a2', a3', a4', -, -, -⟩ := id h'.receiver
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := id h.incoming
  obtain ⟨e1, e2, e3⟩ := liftedFuture_eq_of_path a1 a1' a4 a4' a2 a2' a3 a3' hA sx
  have hH : refHull A B sx sy = refHull A' B' sx sy := by
    have h1 : A.track sx = A'.track sx := by
      unfold Stage.track
      rw [e1]
    change fillH (A.track sx ∪ B.track sy) = fillH (A'.track sx ∪ B'.track sy)
    rw [h1, hB]
  obtain ⟨F, hF, hFf, hx1, hy1, hvx, -, hY1, -⟩ := h.ext
  obtain ⟨F', hF', hFf', hx1', hy1', hvx', -, hY1', -⟩ := h'.ext
  obtain ⟨c, b, hc, hm⟩ := h.affine
  obtain ⟨c', b', hc', hm'⟩ := h'.affine
  have hbij' := h'.bij
  rw [← hH] at hbij' hm'
  obtain ⟨-, -, hf⟩ := corridor_chart_unique h.hull rfl hsx hsy a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5
    b6 b7 h.tip_x h.tip_y hc hc' hxy h.bij hbij' hm hm' hF hF' hFf hFf' hx1
    (hx1'.trans (congrFun e1 sx).symm) hy1 (hy1'.trans hb.symm)
  refine ⟨hf, fun w hw => ?_, ?_⟩
  · rw [h.arg w hw, h'.arg w hw, hH, hf hw]
  · have hFF : EqOn F F' Hbar := by
      have h1 : EqOn F F' QuantumZipper.H := fun w hw => (hFf hw).trans ((hf hw).trans (hFf' hw).symm)
      have h2 : closure QuantumZipper.H = Hbar := Complex.closure_setOfPred_lt_im 0
      rw [← h2] at hF hF' ⊢
      exact h1.of_subset_closure hF hF' subset_closure subset_rfl
    have hemb := (postCutEmbed_congr e1 e2 hFF sx g.x).mono
      (closure_outer_subset p.nx.toNest_valid)
    rw [hY1, hY1']
    congr 1
    refine segment_congr_embed p.nx.toNest_valid e3 hemb ?_
    refine Subset.trans ?_ (N4_1.closure_inner_subset p.nx.toNest_valid)
    refine Subset.trans ?_ frontier_subset_closure
    rw [N4_1.frontier_of_valid p.nx.toNest_valid.1]
    exact subset_union_left

end RefSample

end IGBlueprint.Lib.N27_4
