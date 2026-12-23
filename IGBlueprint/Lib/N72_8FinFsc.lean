import IGBlueprint.Lib.N72_8FinFscFot
import IGBlueprint.Lib.N72_8FinFscRdg
import IGBlueprint.Lib.N72_8FinFscTwo
import IGBlueprint.Lib.N72_7FinKfl
import IGBlueprint.Lib.N72_7FinKst
import IGBlueprint.Lib.N72_7FinKmk
import IGBlueprint.Lib.N72_7FinKgl

/-!
# Node 72.8: `FootStageCrit` and `CopyStage`, the assembly

`held_ae`: for the word `Wc` a stage of any given full set follows each outer edge to its end `Q`, from `SideP` (the programs of the left side) and `BackTurn` (the change of the target of
one program). `stages_ae`: both stages at once, in the two cases of `N72_7FinKfl`: `FlankA` with the picture at the copy of the foot, `FlankB` with the picture at the foot.
**`footStageCrit_of`**, **`copyStage_of`**: from `FlankA`, `FlankB`, `SideP`, `BackTurn` and the ground inputs `Open42_2L`, `WallCopy`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Fsc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full bs bs_valid lp_valid lp_permits fr turn_fr)
open IGBlueprint.Lib.N47_2Fin (slitField)
open IGBlueprint.Lib.N72_7Fin (Cur map_tr)
open IGBlueprint.Lib.N72_7Fin.Fot (up cu slit_bare)
open IGBlueprint.Lib.N72_7Fin.Fkr
open IGBlueprint.Lib.N7_3Fin (realPt_inj)

/-- **From `Along` to `ArrivesL`**: the program reaches the line below some `-m` first at the place of `Q`. -/
theorem arrives_of {k θ x₀ Q v₁ : ℝ} {s : Side} {b : Steps} {u : BoundaryPlan} {h : HField} {X A : Curve} (hQ : 0 < Q) (hO : OuterP X Q v₁ A)
    (hL : N72_7Fin.Fkr.Along x₀ (cu k b u h) (cu k b (up u θ s) h) Q A) : ∃ (m : ℚ) (c q : ℝ), 0 < (m : ℝ) ∧ x₀ < m ∧ q + x₀ = -Q⁻¹ ∧ ArrivesL k b u θ s h m c q ∧
      ∃ r ∈ Ico (0 : ℝ) 1, ∃ r' ∈ Ico (0 : ℝ) 1, (((cu k b (up u θ s) h).part 0 c).part r' 1).map (fr x₀) = A.part r 1 := by
  obtain ⟨Lh, Ls, κ₀, κ₁, κ, k0, k01, k1, k2, eC, ⟨c, hc, eA⟩, eL⟩ := hL
  set L := cu k b (up u θ s) h with hLd
  have tF := turn_fr x₀
  have κ0 : 0 < κ := (k0.trans k01).trans_lt k1
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ
  have frr : ∀ y : ℝ, y + x₀ ≠ 0 → fr x₀ (realPt y) = realPt (-(y + x₀)⁻¹) := fun y hy => by
    show exchange (pt ((y : ℂ) + x₀)) = pt _
    rw [N33_1Fin.exchange_pt (by exact_mod_cast hy)]; push_cast; rfl
  set q := -Q⁻¹ - x₀ with hq
  have hqx : q + x₀ = -Q⁻¹ := by rw [hq]; ring
  have fq : fr x₀ (realPt q) = realPt Q := by rw [frr q (by rw [hqx]; linarith), hqx, inv_neg, neg_neg, inv_inv]
  have lineT : ∀ y : ℝ, y ≤ q → ∃ t ∈ Icc κ 1, L.run t = realPt y := fun y hy => by
    have h0 : y + x₀ < 0 := by linarith
    have h1 : realPt (-(y + x₀)⁻¹) ∈ ((L.part κ 1).map (fr x₀)).trace := by
      rw [eL, N62_7Fin.Slit.line_trace, uIcc_of_ge hQ.le]
      refine ⟨_, ⟨(neg_pos.2 (inv_lt_zero.2 h0)).le, ?_⟩, rfl⟩
      rw [← inv_neg, inv_le_comm₀ (by linarith) hQ]; linarith
    rw [map_tr tF.cont.continuousOn, N15_1.trace_part L κ0.le k2.le le_rfl] at h1
    obtain ⟨_, ⟨t, ht, rfl⟩, e1⟩ := h1
    exact ⟨t, ht, tF.inj (e1.trans (frr y h0.ne).symm)⟩
  have Lκ : L.run κ = realPt q := by
    have h1 : ((L.part κ 1).map (fr x₀)).start = (linePiece Q 0).start := by rw [eL]
    rw [N53_2Fin.start_map_on tF.cont.continuousOn, N60_4Fin.part_start, (N59_1Fin.line_simple hQ.ne').2] at h1
    exact tF.inj (h1.trans fq.symm)
  have κI : κ ∈ Icc (0 : ℝ) 1 := ⟨κ0.le, k2.le⟩
  have q0 : q < 0 := by
    by_contra h1
    obtain ⟨t, ht, e1⟩ := lineT 0 (not_lt.1 h1)
    have h2 : t = 0 := Ls ⟨κ0.le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e1.trans (N7_3Fin.realPt_zero.trans (show L.run 0 = pt 0 from Lh.1).symm))
    linarith [ht.1]
  -- the walk before `κ₁` is away from `q`
  have cl : IsClosed (L.run '' Icc 0 κ₁) := (isCompact_Icc.image (N17_2Window.continuous_run L)).isClosed
  have nq : realPt q ∉ L.run '' Icc 0 κ₁ := by
    rintro ⟨t, ht, e1⟩
    have h1 := Ls ⟨ht.1, ht.2.trans (k1.le.trans k2.le)⟩ κI (e1.trans Lκ.symm)
    linarith [ht.2]
  have n1 : ∀ᶠ y in 𝓝 q, realPt y ∉ L.run '' Icc 0 κ₁ :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.eventually (cl.isOpen_compl.mem_nhds nq)
  obtain ⟨ε, hε, n2⟩ := Metric.eventually_nhds_iff.1 n1
  obtain ⟨m, m1, m2⟩ := exists_rat_btwn (show max (max x₀ 0) (-q - ε) < -q from max_lt (max_lt (by linarith) (by linarith)) (by linarith))
  have m3 : x₀ < m := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt m1
  have m4 : (0 : ℝ) < m := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt m1
  have m5 : -q - ε < m := (le_max_right _ _).trans_lt m1
  obtain ⟨r', hr', e2⟩ := N72_7Fin.Fot.part_end Ls (k0.trans k01) k1 k2.le
  refine ⟨m, κ, q, m4, m3, hqx, ⟨Ls, Lh.2.1, by linarith, Lκ, ⟨κ₀, ⟨k0, k01.trans_lt k1⟩, eC⟩, k2, fun t ht => ?_⟩, c, hc, r', hr', by rw [e2]; exact eA⟩
  have tI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans k2.le⟩
  refine ⟨fun h1 => ?_, fun y e1 => not_le.1 fun h1 => ?_⟩
  · have h2 := Ls tI ⟨zero_le_one, le_rfl⟩ (h1.trans (show L.run 1 = pole from Lh.2.1).symm)
    linarith [ht.2]
  · rcases le_or_gt y q with h2 | h2
    · obtain ⟨t', ht', e3⟩ := lineT y h2
      have h3 := Ls tI ⟨κ0.le.trans ht'.1, ht'.2⟩ (e1.trans e3.symm)
      linarith [ht.2, ht'.1]
    · rcases le_or_gt t κ₁ with h3 | h3
      · exact n2 (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) ⟨t, ⟨ht.1, h3⟩, e1⟩
      · have h4 : fr x₀ (L.run t) ∈ (A.part c 1).trace := by
          rw [← eA, map_tr tF.cont.continuousOn, N15_1.trace_part L (k0.trans k01) k1.le k2.le]; exact ⟨_, ⟨t, ⟨h3.le, ht.2.le⟩, rfl⟩, rfl⟩
        rw [N15_1.trace_part A hc.1 hc.2.le le_rfl] at h4
        have h5 : fr x₀ (L.run t) ∈ A.trace := image_mono (Icc_subset_Icc hc.1 le_rfl) h4
        have h6 : fr x₀ (L.run t) ≠ realPt Q := fun h7 => h2.ne' (realPt_inj (e1.symm.trans (tF.inj (h7.trans fq.symm))))
        have h7 := hO.2.2.1 ⟨h5, h6⟩
        rw [e1, frr y (by linarith)] at h7
        exact N43_4Fin.real_not_half _ h7

/-- **A stage of a given full set follows each outer edge**, almost surely for the word `Wc`. -/
theorem held_ae (h1 : SideP) (h2 : BackTurn) {K : ℝ} (hK : 4 < K) (hK6 : K < 6) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ q ∂coupled (dual K) w, (w, q) ∈ E) :
    ∀ᵐ g ∂(Wc K).field K, (∀ Q v₀ v₁ : ℝ, ExtremeP (cp K g) Q v₀ v₁ → ∀ A, OuterP (cp K g) Q v₁ A → Held K E g Q A) ∧ (cp K g).trace ⊆ closure half := by
  obtain ⟨B, hBc, hB, hBg⟩ := h1 K hK
  have key : ∀ᵐ g ∂(Wc K).field K, ∀ d ∈ B, ∀ m : ℚ, 0 < (m : ℝ) → d.x < m → ∀ c q : ℝ,
      ArrivesL (dual K) (bs d K (Wc K)) d.plan (Side.left).θ .left (slitField d K g) m c q →
      ∃ w Z G f η y ρ r₁, (w, (Z, G)) ∈ E ∧ StgS (dual K) (Side.left).θ (slitField d K g) w Z G f η y q ρ r₁
        ((cu (dual K) (bs d K (Wc K)) (up d.plan (Side.left).θ .left) (slitField d K g)).part 0 c) := by
    refine (ae_ball_iff hBc).2 fun d hd => ae_all_iff.2 fun m => ?_
    obtain ⟨he, hv⟩ := hB d hd
    have hleg : N72_2Fin.Ch.Leg d (Wc K) := ⟨wc_legal hK, he⟩
    by_cases hm : 0 < (m : ℝ) ∧ d.x < m
    · have hk2 : 8 / 3 < dual K := by
        show 8 / 3 < 16 / K
        rw [lt_div_iff₀ (by linarith)]; linarith
      have hang : ∀ i ∈ d.plan, (Side.left).θ - π < i.θ := fun i hi => by
        have h4 := (hv.2.2.1.2 i hi).1
        have h5 : (Side.left).θ = -(-1 : ℝ) * π / 2 := rfl
        rw [h5]; linarith
      have h3 := h2 (dual K) (bs d K (Wc K)) d.plan (Side.left).θ .left m (N47_2Fin.dual_flowing hK) hk2 (bs_valid d K (Wc K)) (lp_valid hv .left) (lp_permits hK hleg hv .left)
        hang hm.1 (fun y hy => wc_reading hK he (by linarith [hm.2])) E hE hf
      filter_upwards [N72_2Fin.Ch.slit_ae hK hleg hv h3] with g hg _ _ using hg
    · exact ae_of_all _ fun g h5 h6 => absurd ⟨h5, h6⟩ hm
  filter_upwards [hBg, key, N49_3Fin.graph_side (by linarith : (0 : ℝ) < K) (wc_legal hK)] with g hg hk hX
  refine ⟨fun Q v₀ v₁ hQ A hA => ?_, hX.2.2⟩
  obtain ⟨d, hd, h3⟩ := hg Q v₀ v₁ hQ A hA
  obtain ⟨m, c, q, m1, m2, hq, h4, r, hr, r', hr', h5⟩ := arrives_of hQ.pos hA h3
  obtain ⟨w, Z, G, f, η, y, ρ, r₁, h6, h7⟩ := hk d hd m m1 m2 c q h4
  rw [slit_bare (hB d hd).1 g] at h5 h7
  exact ⟨d.x, q, w, Z, G, f, η, y, ρ, r₁, _, hq, h6, h7, r, hr, r', hr', h5⟩

/-- The projection of the cover does not see a turn. -/
theorem cone_down {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision} (hd : d.record p x) {z : Sph} (hz : z ∈ closure half) :
    IGBlueprint.ConeCollision.raw (translate (-1) z) = IGBlueprint.ConeCollision.raw z ∧ translate (-1) z ∈ closure half ∧ coneProjection (d.embed (translate (-1) z)) = coneProjection (d.embed z) := by
  have h1 : IGBlueprint.ConeCollision.raw (translate (-1) z) = IGBlueprint.ConeCollision.raw z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show IGBlueprint.ConeCollision.raw (pt (z + -1)) = IGBlueprint.ConeCollision.raw (pt z)
      rw [N72_3Fin.raw_pt, N72_3Fin.raw_pt]
      congr 1
      rw [mul_add, Complex.exp_add, show (fullTurn : ℂ) * Complex.I * -1 = -(2 * π * Complex.I) by unfold fullTurn; push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have h2 : translate (-1) z ∈ closure half := N72_7Fin.Kca.dw_turn.maps' hz
  refine ⟨h1, h2, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e2, -, -, -, e3, -⟩ := hd.1
  have h3 := e3 h2
  have h4 := e3 hz
  rw [e2] at h3 h4
  show (coneProjection ∘ d.embed) _ = (coneProjection ∘ d.embed) _
  rw [h3, h4]
  show d.chart (IGBlueprint.ConeCollision.raw _) = d.chart (IGBlueprint.ConeCollision.raw _)
  rw [h1]

/-- **Both stages at once**, whether the copy of the foot is visited first or the foot. -/
theorem stages_ae (h42 : N72_2Fin.Open42_2L) (sA : N72_7Fin.Kfl.FlankA) (sB : N72_7Fin.Kfl.FlankB) (s5 : SideP) (s7 : WallCopy) (hB : BackTurn) {p : ConeProfile} (hp : Fit p)
    (hc : p.c = crit p.K) (hK6 : p.K < 6) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E) (hf : ∀ w : Word, w.ready → ∀ᵐ q ∂coupled (dual p.K) w, (w, q) ∈ E) (S : WalkTests) :
    AtCur p S fun x d => (∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → FootAt p x d E (banks p x .right) t) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.embed (realPt (1 + d.foot)) → BackAt p x d .left E (banks p x .left) t (d.embed (realPt d.foot)) := by
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose ρ hρ 𝒜 hm hu hA using fun n : ℕ => N72_7Fin.Kst.startP p hp hc _ (held_ae s5 hB hp.1.1 hK6 hE hf) _ (hn n)
  choose ρ' hρ' 𝒜' hm' hu' hA' using fun n : ℕ => N72_7Fin.Fst.startStep p hp _ (kept_ae h42 hp.1.1 hK6 hE hf) _ (hn n)
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), sA p hp hc, sB p hp hc, s7 p hp hc,
    ae_all_iff.2 fun n : ℕ => N72_7Fin.Kmk.markovP p hp (𝒜 n) (hm n) (hu n), ae_all_iff.2 fun n : ℕ => N72_7Fin.Fmk.markovStep p hp _ (hn n) (𝒜' n) (hm' n) (hu' n)]
    with x h1 hxA hxB h2 h3 h3' hfu hs d hd
  have hg := h1 hfu
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl
  have hC := h2 hfu d hF
  have e1 : (N72_4Fin.fut p x).1.W 0 = x.1.W (T p x.1) := by
    show x.1.W (_ + 0) = _
    rw [add_zero]; rfl
  obtain ⟨N₀, hN₀, n1, n2, n3⟩ := N72_7Fin.Fnr.small_nhd hg hd
  have cT : Continuous (translate (-1 : ℂ)) := N72_7Fin.Kca.dw_turn.cont
  set N : Set Sph := translate (-1) ⁻¹' N₀ ∩ closure half with hN
  -- the copy of the small set
  have k1 : ∀ z ∈ N, z ∈ closure half → coneProjection (d.embed z) ∈ disc := fun z hz _ => by
    obtain ⟨-, c2, c3⟩ := cone_down hd.rcd hz.2
    rw [← c3]; exact n1 _ hz.1 c2
  have k2 : ∀ z ∈ N, z ≠ pole := fun z hz e1 => by rw [e1] at hz; exact n2 _ hz.1 rfl
  have k3 : InjOn IGBlueprint.ConeCollision.raw N := fun z hz z' hz' e1 => by
    rw [← (cone_down hd.rcd hz.2).1, ← (cone_down hd.rcd hz'.2).1] at e1
    exact N72_7Fin.Kca.dw_turn.inj (n3 hz.1 hz'.1 e1)
  by_cases hLt : N72_7Fin.Kfl.Later (N72_4Fin.fut p x).1 d.foot
  · -- the copy of the foot is visited first
    have hFl := hxA hfu d hF hLt
    have hN' : translate (-1) ⁻¹' N₀ ∈ 𝓝 (realPt (1 + d.foot)) := cT.continuousAt.preimage_mem_nhds (by
      have : translate (-1) (realPt (1 + d.foot)) = realPt d.foot := by show pt _ = pt _; push_cast; congr 1; ring
      rw [this]; exact hN₀)
    obtain ⟨g, ⟨hW, hX⟩, φ, e, V, O, Q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := N72_7Fin.Kgl.glueP p hp _ x hg d hF hFl (fun n => ⟨ρ n, hρ n, fun s hs t ht => by
      obtain ⟨-, l, -, hl⟩ := hFl
      obtain ⟨v, a, b, c, h⟩ := h3 n hfu s hs.1 t ht (hl s hs t ht).gap
      exact startsAt_sees ⟨v, a, b, c, hA n v h⟩⟩) _ hN'
    rw [e1] at h5
    have hφ : ∀ z ∈ closure half, φ z ∈ closure half := fun z hz => (N72_7Fin.Kca.spot_cht h5).maps hz
    have b1 : N72_7Fin.Kca.dph φ '' closure half ⊆ N₀ := by rintro _ ⟨z, hz, rfl⟩; exact h6 ⟨z, hz, rfl⟩
    have b2 : φ '' closure half ⊆ N := by rintro _ ⟨z, hz, rfl⟩; exact ⟨h6 ⟨z, hz, rfl⟩, hφ z hz⟩
    exact ⟨fun t ht et => foot_of_held hp hc hg hs hd hC n1 n2 n3 hX h5 b1 (hW Q v₀ v₁ h5.extr) ht et,
      fun t ht et => copy_of_held hp hc hg hs hd hC k1 k2 k3 hX h5 b2 (hW Q v₀ v₁ h5.extr) ht et⟩
  · -- the foot is visited first
    have hFl := hxB hfu d hF hLt
    obtain ⟨g, ⟨hW, hX⟩, φ, e, V, O, q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := N72_7Fin.Fnr.glueStep p hp _ x hg d hF hFl.1 hFl.2 (fun n => ⟨ρ' n, hρ' n, fun s hs t ht hgp => by
      obtain ⟨v, a, b, c, h⟩ := h3' n hfu s hs t ht hgp
      exact N72_7Fin.Fnr.starts_sees ⟨v, a, b, c, hA' n v h⟩⟩) N₀ hN₀
    rw [e1] at h5
    have hNr := N72_7Fin.Fnr.near_of hp hg hs hd n1 n2 n3 h5 h6
    have b2 : uph φ '' closure half ⊆ N := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, (uph_cht (spot0_cht h5)).maps hz⟩
      have : translate (-1) (uph φ z) = φ z := by
        show translate (-1) (translate 1 (φ z)) = φ z
        generalize φ z = y
        induction y using OnePoint.rec with
        | infty => rfl
        | coe c => show pt (c + 1 + -1) = pt c; congr 1; ring
      show translate (-1) (uph φ z) ∈ N₀
      rw [this]; exact h6 ⟨z, hz, rfl⟩
    exact ⟨fun t ht et => foot_of_kept hg hs hd hX hNr (hW q v₀ v₁ h5.extr) ht et,
      fun t ht et => copy_of_kept hp hc hg hs hd hC k1 k2 n3 k3 hX h5 hNr h6 b2 (hW q v₀ v₁ h5.extr) ht et⟩

/-- **`FootStageCrit`** from the two cases, `SideP`, `BackTurn` and the ground inputs. -/
theorem footStageCrit_of (h42 : N72_2Fin.Open42_2L) (sA : N72_7Fin.Kfl.FlankA) (sB : N72_7Fin.Kfl.FlankB) (s5 : SideP) (s7 : WallCopy) (hB : BackTurn) : Ftr.FootStageCrit :=
  fun p hp hc hK6 E hE hf S _ => by
    filter_upwards [stages_ae h42 sA sB s5 s7 hB hp hc hK6 hE hf S] with x h h1 h2 d hd using (h h1 h2 d hd).1

/-- **`CopyStage`** from the two cases, `SideP`, `BackTurn` and the ground inputs. -/
theorem copyStage_of (h42 : N72_2Fin.Open42_2L) (sA : N72_7Fin.Kfl.FlankA) (sB : N72_7Fin.Kfl.FlankB) (s5 : SideP) (s7 : WallCopy) (hB : BackTurn) : CopyStage :=
  fun p hp hc hK6 E hE hf S _ => by
    filter_upwards [stages_ae h42 sA sB s5 s7 hB hp hc hK6 hE hf S] with x h h1 h2 d hd c hc' _ t ht et using (h h1 h2 d hd).2 t ⟨ht.1, ht.2.trans hc'.2⟩ et

end IGBlueprint.Lib.N72_8Fin.Fsc
