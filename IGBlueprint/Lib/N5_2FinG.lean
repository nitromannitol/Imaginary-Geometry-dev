import IGBlueprint.Lib.N15_6S
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N5_1
import IGBlueprint.Lib.N4_4

/-!
# Node 5.2, final assembly, part G: the curve of the pocket word lands beyond its last mark

IG.tex 2001-2010. The flank of the pocket turns the total of one side into exactly `-2`, reached at
the last mark `e`, `|e| = ρ`; all the nearer cumulatives and those of the other side exceed `-2`.
Almost surely the lifetime is finite, the curve ends at a real point strictly beyond `e`, and never
visits a point at or beyond `e` before (`Land`).

* `land_of`: along one run, for the right side;
* `ae_land_right`: on the stage law, for the right side; `ae_land`: for both sides, by reflection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint

/-- The landing strictly beyond the distance `ρ` on the side `s`, at a finite lifetime, without an
earlier visit at or beyond this distance. -/
def Land (s : Side) (ρ : ℝ) (a : Stage) : Prop :=
  a.life < ⊤ ∧ 0 < a.life ∧ (∃ x : ℝ, ρ < s.sign * x ∧ a.η a.life.toNNReal = (x : ℂ)) ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → ∀ x : ℝ, ρ ≤ s.sign * x → a.η t ≠ (x : ℂ)

/-- **A sum over an initial segment is zero or a cumulative sum at one of its members.** -/
theorem sum_downset {n : ℕ} (x r v : Fin n → ℝ) (w₀ : ℝ) (hx : ∀ i j, |x i| ≤ |x j| ↔ i ≤ j)
    (hS : ∀ i j, i ≤ j → v j = w₀ → v i = w₀) :
    (∑ i ∈ Finset.univ.filter (fun i => v i = w₀), r i) = 0 ∨
      ∃ j, v j = w₀ ∧ (∑ i ∈ Finset.univ.filter (fun i => v i = w₀), r i) =
        ∑ i, if |x i| ≤ |x j| then r i else 0 := by
  by_cases hne : (Finset.univ.filter (fun i => v i = w₀)).Nonempty
  · right
    set j := (Finset.univ.filter (fun i => v i = w₀)).max' hne with hjdef
    have hj : v j = w₀ := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    refine ⟨j, hj, ?_⟩
    have e : Finset.univ.filter (fun i => v i = w₀) =
        Finset.univ.filter (fun i => |x i| ≤ |x j|) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hx]
      exact ⟨fun hi => Finset.le_max' _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
        fun hi => hS i j hi hj⟩
    rw [e, Finset.sum_filter]
  · left
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]

/-- The word of a pocket whose flank lies on the side `s`, at distance `ρ`. -/
structure FlankWord (s : Side) (ρ : ℝ) (w : Word) : Prop where
  ready : w.ready
  pos : 0 < ρ
  left : ∀ i j, |w.xL i| ≤ |w.xL j| ↔ i ≤ j
  right : ∀ i j, |w.xR i| ≤ |w.xR j| ↔ i ≤ j
  root : (0 : ℝ) ∈ w.sites s
  edge : s.sign * ρ ∈ w.sites s
  far : ∀ x ∈ w.sites s, |x| ≤ ρ
  near : ∀ r, 0 ≤ r → r < ρ → -2 < w.cum s r
  at_edge : w.cum s ρ = -2
  opp : ∀ r, 0 ≤ r → -2 < w.cum s.opp r

theorem ray_right {x : ℝ} : x ∈ Side.right.ray ↔ 0 < x := by
  simp [Side.ray, Side.sign]

theorem sign_right : Side.right.sign = 1 := by simp [Side.sign]
theorem sign_left : Side.left.sign = -1 := by simp [Side.sign]

/-- **The landing along one run**, for the right side. -/
theorem land_of {k ρ : ℝ} {w : Word} (hF : FlankWord .right ρ w) (a : Stage) {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.toDrive.left w i t) (fun i t => a.toDrive.right w i t) b a.life)
    (hfr : a.toDrive.frozen w) (hg : a.generated)
    (h26 : (∃ t, a.toDrive.swallows ρ t) ∨ (a.life < ⊤ ∧ a.toDrive.exposed ρ a.life.toNNReal))
    (hne : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a.η t ≠ (ρ : ℂ)) (hsimp : SimpleStage a) :
    Land .right ρ a := by
  have hρ := hF.pos
  have hfp := hp.isForcePath
  have hW : Continuous a.W := hfr.1
  have hW0 : a.W 0 = 0 := hfp.w_zero
  -- the mark at the edge
  obtain ⟨j₀, hj₀⟩ : ∃ j, w.xR j = ρ := by
    obtain ⟨b, hb⟩ := hF.edge
    rw [sign_right, one_mul] at hb
    have hb' : (ρ, b) ∈ w.right := hb
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hb'
    refine ⟨j, ?_⟩
    show (w.right.get j).1 = ρ
    rw [hj]
  have hfar : ∀ j, w.xR j ≤ ρ := fun j =>
    (le_abs_self _).trans (hF.far _ ⟨w.ρR j, List.mem_iff_get.2 ⟨j, rfl⟩⟩)
  have hR0 : ∀ j, 0 ≤ w.xR j := hF.ready.1.2.2.2
  have hcumR : ∀ r, w.cum .right r =
      ∑ i : Fin w.right.length, if |w.xR i| ≤ r then w.ρR i else 0 := fun r => rfl
  have hcumL : ∀ r, w.cum .left r =
      ∑ i : Fin w.left.length, if |w.xL i| ≤ r then w.ρL i else 0 := fun r => rfl
  have hV1 : Continuous (a.V .right j₀) := hfr.2.1 .right j₀
  have hcV : Continuous (fun s => (a.W s, fun i => a.toDrive.left w i s,
      fun i => a.toDrive.right w i s)) :=
    hW.prodMk ((continuous_pi fun (i : Fin w.left.length) => hfr.2.1 .left i.val).prodMk
      (continuous_pi fun (i : Fin w.right.length) => hfr.2.1 .right i.val))
  -- a swallowing of the edge happens at the lifetime
  have hA : ∀ t, a.toDrive.swallows ρ t → (t : ℝ≥0∞) = a.life := by
    intro t hs
    have hlt : ∀ v : ℝ≥0, v < t → (v : ℝ≥0∞) < a.life := fun v hv =>
      lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv) hs.2.1
    have hc := N2_7Life.contact_of_swallows_lt a.toDrive hW hW0 hV1 hρ
      ((hfp.vR_zero j₀).trans hj₀) (fun v hv => hfp.w_le_vR (hlt v hv) j₀)
      (fun v hv => (hfp.vR_eq (hlt v hv) j₀).trans (by rw [hj₀]; rfl))
      (fun v hv => hfp.intervalIntegrable_forceR (hlt v hv) j₀) hs
    refine le_antisymm hs.2.1 (not_lt.1 fun htl => hfp.not_threshold htl (Or.inr ?_))
    have hall : ∀ j : Fin w.right.length, a.toDrive.right w j t = a.W t := by
      intro j
      have hj : j ≤ j₀ := (hF.right j j₀).1 (by
        rw [abs_of_nonneg (hR0 j), abs_of_nonneg (hR0 j₀), hj₀]; exact hfar j)
      refine le_antisymm ?_ (hfp.w_le_vR htl j)
      have h1 : a.toDrive.right w j t ≤ a.toDrive.right w j₀ t := hfp.monotone_vR htl hj
      exact h1.trans (le_of_eq hc.1)
    have e : Finset.univ.filter (fun i => a.toDrive.right w i t = a.W t) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => hall j
    rw [e, ← hF.at_edge, hcumR]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => (ite_eq_left ?_).symm)
    rw [abs_of_nonneg (hR0 i)]
    exact hfar i
  -- the lifetime is not reached with the edge exposed
  have hB : ¬ (a.life < ⊤ ∧ a.toDrive.exposed ρ a.life.toNNReal) := by
    rintro ⟨hfin, hex⟩
    have hTl : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin.ne
    set T := a.life.toNNReal with hT
    rcases (zero_le : (0 : ℝ≥0) ≤ T).eq_or_lt with h0 | h0
    · have hl0 : a.life = 0 := by rw [← hTl, ← h0]; rfl
      exact hF.ready.2 (hfp.threshold_of_eq_zero hl0)
    · have hlt : ∀ s : ℝ≥0, s < T → (s : ℝ≥0∞) < a.life := fun s hs => by
        rw [← hTl]; exact ENNReal.coe_lt_coe.2 hs
      have hgap : a.W T < a.V .right j₀ T :=
        N2_7Run.gap_pos_of_exposed a.toDrive hW hW0 hV1 hρ ((hfp.vR_zero j₀).trans hj₀)
          (fun s hs => hfp.w_le_vR (hlt s hs) j₀)
          (fun s hs => (hfp.vR_eq (hlt s hs) j₀).trans (by rw [hj₀]; rfl))
          (fun s hs => hfp.intervalIntegrable_forceR (hlt s hs) j₀) hex
      have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
      have hbefore : ∀ᶠ t in 𝓝[<] T, ((t : ℝ≥0) : ℝ≥0∞) < a.life := by
        filter_upwards [self_mem_nhdsWithin] with t ht using hlt t ht
      have cW : Tendsto a.W (𝓝[<] T) (𝓝 (a.W T)) := (hW.tendsto T).mono_left nhdsWithin_le_nhds
      have cL : ∀ i, Tendsto (fun t => a.toDrive.left w i t) (𝓝[<] T)
          (𝓝 (a.toDrive.left w i T)) := fun i =>
        ((hfr.2.1 .left i.val).tendsto T).mono_left nhdsWithin_le_nhds
      have cR : ∀ i, Tendsto (fun t => a.toDrive.right w i t) (𝓝[<] T)
          (𝓝 (a.toDrive.right w i T)) := fun i =>
        ((hfr.2.1 .right i.val).tendsto T).mono_left nhdsWithin_le_nhds
      rcases hfp.threshold_of_tendsto h0 hTl
        ((hcV.tendsto _).mono_left nhdsWithin_le_nhds) with h | h
      · rcases sum_downset w.xL w.ρL (fun i => a.toDrive.left w i T) (a.W T) hF.left
          (fun i j hij hj => le_antisymm
            (le_of_tendsto_of_tendsto (cL i) cW (hbefore.mono fun t ht => hfp.vL_le_w ht i))
            (hj ▸ le_of_tendsto_of_tendsto (cL j) (cL i)
              (hbefore.mono fun t ht => hfp.antitone_vL ht hij))) with h1 | ⟨j, -, h1⟩
        · rw [h1] at h; norm_num at h
        · rw [h1, ← hcumL] at h
          exact absurd h (not_le.2 (hF.opp _ (abs_nonneg _)))
      · rcases sum_downset w.xR w.ρR (fun i => a.toDrive.right w i T) (a.W T) hF.right
          (fun i j hij hj => le_antisymm
            (hj ▸ le_of_tendsto_of_tendsto (cR i) (cR j)
              (hbefore.mono fun t ht => hfp.monotone_vR ht hij))
            (le_of_tendsto_of_tendsto cW (cR i) (hbefore.mono fun t ht => hfp.w_le_vR ht i)))
          with h1 | ⟨j, hj, h1⟩
        · rw [h1] at h; norm_num at h
        · rw [h1, ← hcumR] at h
          refine absurd h (not_le.2 (hF.near _ (abs_nonneg _) ?_))
          rw [abs_of_nonneg (hR0 j)]
          refine lt_of_le_of_ne (hfar j) fun he => ?_
          have hjj : j = j₀ := le_antisymm ((hF.right j j₀).1 (by rw [he, hj₀]))
            ((hF.right j₀ j).1 (by rw [he, hj₀]))
          rw [hjj] at hj
          exact hgap.ne' hj
  obtain ⟨t, hs⟩ := h26.resolve_right hB
  have htl := hA t hs
  have hfin : a.life < ⊤ := by rw [← htl]; exact ENNReal.coe_lt_top
  have hLt : a.life.toNNReal = t := by rw [← htl]; rfl
  have hpos : 0 < a.life := by
    rw [← htl]; exact ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hs.1)
  obtain ⟨⟨hrIm, hrRe, -⟩, habs⟩ := hsimp.2.2 .right ρ (ray_right.2 hρ) t hs
  have hre0 : 0 < (a.η t).re := ray_right.1 hrRe
  have hreal : a.η t = (((a.η t).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hrIm])
  have hre1 : ρ < (a.η t).re := by
    rw [abs_of_pos hρ, abs_of_pos hre0] at habs
    refine lt_of_le_of_ne habs fun he => hne t hs.2.1 ?_
    rw [hreal, ← he]
  refine ⟨hfin, hpos, ⟨(a.η t).re, by rw [sign_right, one_mul]; exact hre1, by rw [hLt]; exact hreal⟩,
    fun u hu x hx hux => ?_⟩
  rw [sign_right, one_mul] at hx
  rcases hx.eq_or_lt with h1 | h1
  · exact hne u hu.le (by rw [hux, h1])
  · have hut : u < t := by
      rw [← htl] at hu
      exact ENNReal.coe_lt_coe.1 hu
    exact N5_1.not_exposed_right hg hW hW0 hu hux hρ h1 (hs.2.2.2 u hut)

/-- The total on a side is the cumulative beyond every mark. -/
theorem total_eq_cum {w : Word} {s : Side} {r : ℝ} (h : ∀ x ∈ w.sites s, |x| ≤ r) :
    w.total s = w.cum s r := by
  show (∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2) =
    ∑ i : Fin (w.atSide s).length, if |((w.atSide s).get i).1| ≤ r then ((w.atSide s).get i).2 else 0
  refine Finset.sum_congr rfl fun i _ => (ite_eq_left ?_).symm
  exact h _ ⟨_, List.mem_iff_get.2 ⟨i, rfl⟩⟩

theorem exists_far (w : Word) (s : Side) : ∃ r, 0 ≤ r ∧ ∀ x ∈ w.sites s, |x| ≤ r := by
  refine ⟨∑ i : Fin (w.atSide s).length, |((w.atSide s).get i).1|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  rintro x ⟨b, hb⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
  have : |x| = |((w.atSide s).get i).1| := by rw [hi]
  rw [this]
  exact Finset.single_le_sum (f := fun i => |((w.atSide s).get i).1|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- **The landing on every run of the right flank word.** -/
theorem ae_land_right {k ρ : ℝ} (hk : flowing k) {w : Word} (hF : FlankWord .right ρ w) {e : Experiment}
    {X : e.space → Stage} (hR : Runs k w e.law X) (hlaw : e.law.map X = stageLaw k w) :
    ∀ᵐ ω ∂e.law, Land .right ρ (X ω) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hedge : ρ ∈ w.sites .right := by
    have := hF.edge
    rwa [sign_right, one_mul] at this
  have htot : w.total .right = -2 := (total_eq_cum hF.far).trans hF.at_edge
  have hl : -2 < w.total .left := by
    obtain ⟨r, hr, h⟩ := exists_far w .left
    rw [total_eq_cum h]
    exact hF.opp r hr
  have h26 := IGBlueprint.n2_6 k w hk.1 hF.ready
    (by rw [htot]; exact N2_7.neg_two_lt_avoid hk.1) hl ρ
    ⟨hedge, fun x hx => (le_abs_self x).trans (hF.far x hx)⟩
  have h28 := IGBlueprint.n2_8 k w hk' hF.ready
  rw [← hlaw] at h26 h28
  have hXa : AEMeasurable X e.law := hR.1.aemeasurable
  have h26' := ae_of_ae_map hXa h26
  have h28' := ae_of_ae_map hXa h28
  have hne := N4_4.ae_ne_of_runs_covered (s := .right) hk' hF.ready.1 hedge (ray_right.2 hF.pos)
    ⟨0, hF.root, by rw [abs_zero]; exact abs_pos.2 hF.pos.ne'⟩
    (by
      rw [abs_of_pos hF.pos, hF.at_edge]
      unfold crit
      linarith [hk.2]) hR
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  filter_upwards [h26', h28', hne, hE.2.2.2.2, hae] with ω h6 h8 h4 hp hfg
  exact land_of hF (X ω) hp hfg.1 hfg.2 (h6.resolve_left hF.pos.ne') h4 h8

/-! ### The left side, by reflection -/

theorem sites_swap {w : Word} {s : Side} {x : ℝ} (hx : x ∈ w.swap.sites s) :
    -x ∈ w.sites s.opp := by
  obtain ⟨b, hb⟩ := hx
  cases s with
  | left =>
    have hb' : (x, b) ∈ w.right.map (fun p : ℝ × ℝ => (-p.1, p.2)) := hb
    obtain ⟨p, hp, he⟩ := List.mem_map.1 hb'
    refine ⟨p.2, ?_⟩
    have h1 : -p.1 = x := congrArg Prod.fst he
    have : -x = p.1 := by rw [← h1, neg_neg]
    rw [this]
    exact hp
  | right =>
    have hb' : (x, b) ∈ w.left.map (fun p : ℝ × ℝ => (-p.1, p.2)) := hb
    obtain ⟨p, hp, he⟩ := List.mem_map.1 hb'
    refine ⟨p.2, ?_⟩
    have h1 : -p.1 = x := congrArg Prod.fst he
    have : -x = p.1 := by rw [← h1, neg_neg]
    rw [this]
    exact hp

theorem sites_swap' {w : Word} {s : Side} {x : ℝ} (hx : x ∈ w.sites s) :
    -x ∈ w.swap.sites s.opp := by
  obtain ⟨b, hb⟩ := hx
  cases s with
  | left =>
    have h : (-x, b) ∈ w.left.map (fun p : ℝ × ℝ => (-p.1, p.2)) := List.mem_map.2 ⟨(x, b), hb, rfl⟩
    exact ⟨b, h⟩
  | right =>
    have h : (-x, b) ∈ w.right.map (fun p : ℝ × ℝ => (-p.1, p.2)) := List.mem_map.2 ⟨(x, b), hb, rfl⟩
    exact ⟨b, h⟩

theorem FlankWord.swap {ρ : ℝ} {w : Word} (hF : FlankWord .left ρ w) :
    FlankWord .right ρ w.swap where
  ready := N5_4.swap_ready w hF.ready
  pos := hF.pos
  left i j := by
    rw [N15_3.xL_swap, N15_3.xL_swap, abs_neg, abs_neg]
    exact hF.right _ _
  right i j := by
    rw [N15_3.xR_swap, N15_3.xR_swap, abs_neg, abs_neg]
    exact hF.left _ _
  root := by
    have := sites_swap' hF.root
    rwa [neg_zero] at this
  edge := by
    have := sites_swap' hF.edge
    rwa [sign_left, neg_one_mul, neg_neg, ← one_mul ρ, ← sign_right] at this
  far x hx := by
    have := hF.far _ (sites_swap hx)
    rwa [abs_neg] at this
  near r h0 h1 := by rw [N5_4.cum_swap]; exact hF.near r h0 h1
  at_edge := by rw [N5_4.cum_swap]; exact hF.at_edge
  opp r h0 := by rw [N5_4.cum_swap]; exact hF.opp r h0

theorem land_refl {ρ : ℝ} {a : Stage} (h : Land .right ρ (N1_1.reflStage a)) : Land .left ρ a := by
  have hη : ∀ t, a.η t = InteractingSLE.LP.reflectC ((N1_1.reflStage a).η t) := fun t => by
    show a.η t = InteractingSLE.LP.reflectC (InteractingSLE.LP.reflectC (a.η t))
    simp
  obtain ⟨h1, h2, ⟨x, hx, he⟩, h3⟩ := h
  refine ⟨h1, h2, ⟨-x, ?_, ?_⟩, fun t ht y hy hty => h3 t ht (-y) ?_ ?_⟩
  · rw [sign_left, neg_one_mul, neg_neg]
    rwa [sign_right, one_mul] at hx
  · rw [hη]
    have he' : (N1_1.reflStage a).η a.life.toNNReal = (x : ℂ) := he
    rw [he']
    simp [InteractingSLE.LP.reflectC]
  · rw [sign_left, neg_one_mul] at hy
    rwa [sign_right, one_mul]
  · show InteractingSLE.LP.reflectC (a.η t) = _
    rw [hty]
    simp [InteractingSLE.LP.reflectC]

/-- **The landing on every run of the flank word**, on either side. -/
theorem ae_land {k ρ : ℝ} (hk : flowing k) {s : Side} {w : Word} (hF : FlankWord s ρ w)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X)
    (hlaw : e.law.map X = stageLaw k w) : ∀ᵐ ω ∂e.law, Land s ρ (X ω) := by
  cases s with
  | right => exact ae_land_right hk hF hR hlaw
  | left =>
    obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
    have hR' : Runs k w.swap e.law (N1_1.reflStage ∘ X) :=
      ⟨N1_1.measurable_reflStage.comp hXm, ⟨F, -B, N15_3.evolves_swap hE⟩, by
        filter_upwards [hae] with ω hω
        exact ⟨N15_3.frozen_swap hω.1, N1_1.generated_refl hω.2⟩⟩
    have hlaw' : e.law.map (N1_1.reflStage ∘ X) = stageLaw k w.swap :=
      N2_3.isStageLaw_unique hk.1 (N15_3.ordered_swap hF.ready.1)
        ⟨e, _, hR', hR'.1.aemeasurable, rfl⟩
        (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 (N15_3.ordered_swap hF.ready.1)))
    filter_upwards [ae_land_right hk hF.swap hR' hlaw'] with ω hω
    exact land_refl hω

end IGBlueprint.Lib.N5_2Fin
