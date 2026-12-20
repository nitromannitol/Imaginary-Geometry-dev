import IGBlueprint.Lib.N4_5ZH

/-!
# Node 4.5, the jump limits (d): the order of the limits

* `lc_neBot`, `lam_pos`, `bval_base`: the closing filter is proper, `λ_s > 0` eventually, and at
  a point `y` of the side ray the boundary value is `Re f_s(hR y)` with `hR y` alive.
* **`hR_strictMonoOn`**: the chart is increasing on the side ray (the renormalized maps tend to
  the identity and the real forward flow preserves order).
* `cls`, `espec`: the limit jumps, read from the position of each force point against the base
  `hR '' ray`: its chart preimage on the base, `0` between the start and the base, `±∞` beyond.
* **`espec_order`**: the order hypotheses (iii) and the values (ii) of `N4_5ZG.flowData6_of_order`
  for `espec`.
* **`flowData6_of_limits`**: condition (d) from the limits of the jumps of the driver, of the
  opposite side, and of the same-side force points off the base. The base points are
  `N4_5ZH.base_right` / `base_left`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ZI

open IGBlueprint IGBlueprint.Lib.N4_5W IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZH
open QuantumZipper (fwdMap fwdHull IsForwardSol)

local notation "QH" => QuantumZipper.H

variable {a : Stage} {p : Pocket}

theorem lc_neBot (hp : p.ofChord a.path) (hgen : a.generated)
    (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) : (lc a p).NeBot := by
  obtain ⟨t, ht, -⟩ := IGBlueprint.Lib.N4_5ZF.opp_time hp hgen hl hs le_rfl
  have : (𝓝[<] closeTime a p).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, ht⟩
  refine this.comap_of_range_mem (mem_of_superset self_mem_nhdsWithin fun x hx => ?_)
  exact ⟨x.toNNReal, ENNReal.coe_toNNReal (ne_top_of_lt hx)⟩

theorem lam_pos (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) :
    ∀ᶠ s : ℝ≥0 in lc a p, 0 < lamF a p s := by
  obtain ⟨r, hr, hev⟩ := pre hp hgen hs hl hW hW0
  filter_upwards [hr.eventually_gt_atTop 1, hev] with s h1 h2
  obtain ⟨ψ, hpos, -⟩ := flow_univ a p hp hW s h1 h2.1 h2.2
  exact hpos

/-- **The boundary value at a point of the side ray** is the forward map at its base point, at
every time at which the pocket is off the hull. -/
theorem bval_base_at (hp : p.ofChord a.path) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    (hW0 : a.W 0 = 0) {s : ℝ≥0}
    (hsv : ∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ))
    {y : ℝ} (hy : y ∈ p.side.ray) :
    ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (hR p y : ℂ) s u ∧
      bval a p s y = (u s).re := by
  obtain ⟨x, hxq, hx, δ, hδ, hball⟩ := base_data hp hy
  have hxe : x = hR p y := by
    unfold hR; rw [hxq]; rfl
  subst hxe
  obtain ⟨-, hφH, -, hφim, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  have hdisj : Disjoint (ball (hR p y : ℂ) δ)
      (fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) := by
    rw [Set.disjoint_left]
    intro z hz hzK
    have hzD := hball z hzK.1 (mem_ball.1 hz)
    rw [← hφim] at hzD
    obtain ⟨z', hz', rfl⟩ := hzD
    exact hsv z' hz' hzK
  have hne : hR p y ≠ 0 := fun h => by
    have h' : 0 < p.side.sign * hR p y := hx
    rw [h, mul_zero] at h'; exact lt_irrefl _ h'
  obtain ⟨u, hu⟩ := InteractingSLE.ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hW
    (by simp only [Real.toNNReal_zero, hW0]; exact hne) s.2 hδ hdisj
  have hpole : p.chart (pt (y : ℂ)) ≠ pole := by
    show p.chart (realPt y) ≠ pole
    rw [hxq]; exact OnePoint.coe_ne_infty _
  have hv : value (p.chart (pt (y : ℂ))) = (hR p y : ℂ) := by
    show value (p.chart (realPt y)) = _
    rw [hxq]; rfl
  have hT := tendsto_fwdMap s.2 hu (l := 𝓝[QH] (y : ℂ)) (Φ := localCoord p.chart)
    (by rw [← hv]; exact IGBlueprint.Lib.N4_5ZD.chart_tendsto hp hpole)
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact alive_of_not_hull s.2 ⟨hφH hz, hsv z hz⟩)
  have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
  refine ⟨u, hu, ?_⟩
  rw [← QuantumZipper.ASep.fwdMap_eq_any hu ⟨s.coe_nonneg, le_rfl⟩]
  exact congrArg Complex.re hT.limUnder_eq

theorem bval_base (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {y : ℝ}
    (hy : y ∈ p.side.ray) :
    ∀ᶠ s : ℝ≥0 in lc a p, ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (hR p y : ℂ) s u ∧
      bval a p s y = (u s).re := by
  obtain ⟨r, hr, hev⟩ := pre hp hgen hs hl hW hW0
  filter_upwards [hev] with s hsv
  exact bval_base_at hp hW hW0 hsv.1 hy

/-- **The chart is increasing on the side ray.** -/
theorem hR_strictMonoOn (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) :
    StrictMonoOn (hR p) p.side.ray := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have := lc_neBot hp hgen hl hs
  have t₁ := jump_of_bval hp hgen hs hl hW hW0 (J := fun s => bval a p s y₁) (y := y₁)
    (Eventually.of_forall fun _ => rfl)
  have t₂ := jump_of_bval hp hgen hs hl hW hW0 (J := fun s => bval a p s y₂) (y := y₂)
    (Eventually.of_forall fun _ => rfl)
  set m : ℝ := (y₁ + y₂) / 2
  have h₁ := t₁.eventually (gt_mem_nhds (show ((y₁ : ℝ) : EReal) < (m : EReal) from
    EReal.coe_lt_coe_iff.2 (by simp only [m]; linarith)))
  have h₂ := t₂.eventually (lt_mem_nhds (show (m : EReal) < ((y₂ : ℝ) : EReal) from
    EReal.coe_lt_coe_iff.2 (by simp only [m]; linarith)))
  obtain ⟨s, hs₁, hs₂, hlam, ⟨u₁, hu₁, hb₁⟩, ⟨u₂, hu₂, hb₂⟩⟩ := (h₁.and (h₂.and
    ((lam_pos hp hgen hs hl hW hW0).and ((bval_base hp hgen hs hl hW hW0 hy₁).and
      (bval_base hp hgen hs hl hW hW0 hy₂))))).exists
  have hlt' : bval a p s y₁ < bval a p s y₂ := by
    have e1 := EReal.coe_lt_coe_iff.1 hs₁
    have e2 := EReal.coe_lt_coe_iff.1 hs₂
    have : lamF a p s * bval a p s y₁ < lamF a p s * bval a p s y₂ := by linarith
    exact lt_of_mul_lt_mul_left this hlam.le
  rw [hb₁, hb₂] at hlt'
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with h | h
  · have := QuantumZipper.F1.isForwardSol_lt_of_lt s.2 h hu₂ hu₁ s ⟨s.coe_nonneg, le_rfl⟩
    linarith
  · have e1 := QuantumZipper.ASep.fwdMap_eq_any hu₁ ⟨s.coe_nonneg, le_rfl⟩
    have e2 := QuantumZipper.ASep.fwdMap_eq_any hu₂ ⟨s.coe_nonneg, le_rfl⟩
    rw [h] at e2
    rw [← e1, ← e2] at hlt'
    exact lt_irrefl _ hlt'

/-! ### The classified limits and their order -/

open IGBlueprint.Lib.N4_5Y IGBlueprint.Lib.N4_5ZG

theorem jstep_bot (x : ℝ) : jstep ⊥ x = 1 := by simp [jstep]

theorem jstep_top (x : ℝ) : jstep ⊤ x = 0 := by simp [jstep]

theorem ite_one_zero {A B : Prop} [Decidable A] [Decidable B] (h : A ↔ B) :
    (if A then (1 : ℝ) else 0) = if B then 1 else 0 := if_congr h rfl rfl

theorem ivt (hp : p.ofChord a.path) {r x x' : ℝ} (hx : x ∈ p.side.ray) (hx' : x' ∈ p.side.ray)
    (h1 : hR p x ≤ r) (h2 : r ≤ hR p x') : ∃ y ∈ p.side.ray, hR p y = r := by
  have hpre : IsPreconnected (hR p '' p.side.ray) :=
    (convex_ray p.side).isPreconnected.image _ (continuousOn_hR hp)
  exact hpre.Icc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hx') ⟨h1, h2⟩

open Classical in
/-- The limit of a force point at the real value `r`: its preimage on the base when `r` is a base
value, `st` when `r` lies between the start and the base, `far` when it lies beyond the base. -/
def cls (p : Pocket) (r : ℝ) (st far : EReal) : EReal :=
  if h : ∃ y ∈ p.side.ray, hR p y = r then ((Classical.choose h : ℝ) : EReal)
  else if ∀ x ∈ p.side.ray, p.side.sign * r < p.side.sign * hR p x then st else far

open Classical in
theorem cls_cases (hp : p.ofChord a.path) (r : ℝ) (st far : EReal) :
    (∃ y ∈ p.side.ray, hR p y = r ∧ cls p r st far = (y : EReal)) ∨
    (cls p r st far = st ∧ ∀ x ∈ p.side.ray, p.side.sign * r < p.side.sign * hR p x) ∨
    (cls p r st far = far ∧ ∀ x ∈ p.side.ray, p.side.sign * hR p x < p.side.sign * r) := by
  unfold cls
  by_cases h : ∃ y ∈ p.side.ray, hR p y = r
  · refine Or.inl ⟨_, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
    simp only [h, ↓reduceDIte]
  by_cases h' : ∀ x ∈ p.side.ray, p.side.sign * r < p.side.sign * hR p x
  · refine Or.inr (Or.inl ⟨?_, h'⟩)
    simp only [h, ↓reduceDIte]
    exact ite_eq_left_iff.2 fun hn => absurd h' hn
  refine Or.inr (Or.inr ⟨?_, fun x hx => ?_⟩)
  · simp only [h, ↓reduceDIte]
    exact ite_eq_right_iff.2 fun hn => absurd hn h'
  push Not at h'
  obtain ⟨x', hx', hle⟩ := h'
  by_contra hc
  push Not at hc
  cases hs : p.side <;> simp only [hs, Side.sign, neg_mul, one_mul, neg_le_neg_iff] at hle hc
  · exact h (ivt hp hx hx' hc hle)
  · exact h (ivt hp hx' hx hle hc)

/-- **The classified limit jumps** of a pocket: on a right pocket the driver and the left points
go to `⊥` and a right point goes to `cls`; on a left pocket symmetrically. -/
def espec (w : Word) (p : Pocket) : Jx w → EReal :=
  match p.side with
  | .right => Sum.elim (fun _ => ⊥)
      (Sum.elim (fun _ => ⊥) (fun i => cls p (max 0 (w.xR i)) ((0 : ℝ) : EReal) ⊤))
  | .left => Sum.elim (fun _ => ⊤)
      (Sum.elim (fun i => cls p (min 0 (w.xL i)) ((0 : ℝ) : EReal) ⊥) (fun _ => ⊤))

theorem ray_right (hs : p.side = .right) {x : ℝ} (hx : x ∈ p.side.ray) : 0 < x := by
  have h : 0 < p.side.sign * x := hx
  rwa [hs, Side.sign, one_mul] at h

theorem ray_left (hs : p.side = .left) {x : ℝ} (hx : x ∈ p.side.ray) : x < 0 := by
  have h : 0 < p.side.sign * x := hx
  rw [hs, Side.sign] at h; linarith

theorem not_ray_right (hs : p.side = .right) {x : ℝ} (hx : x ∉ p.side.ray) : x ≤ 0 := by
  have h : ¬ 0 < p.side.sign * x := hx
  rw [hs, Side.sign, one_mul] at h; linarith

theorem not_ray_left (hs : p.side = .left) {x : ℝ} (hx : x ∉ p.side.ray) : 0 ≤ x := by
  have h : ¬ 0 < p.side.sign * x := hx
  rw [hs, Side.sign] at h; linarith

/-- **The order on the side ray** (hypothesis (iii) of `flowData6_of_order`). -/
theorem espec_side (w : Word) (hp : p.ofChord a.path) (hm : StrictMonoOn (hR p) p.side.ray) :
    ∀ x ∉ p.changes w, x ∈ p.side.ray → ∀ j,
      jstep (espec w p j) x = jstep (e₀ w j) (p.atReal x) := by
  intro x _ hxr j
  have hb := (base_pt hp hxr).2
  show _ = jstep (e₀ w j) (hR p x)
  cases hs : p.side
  · have hx0 := ray_left hs hxr
    have hb0 := ray_left hs hb
    rcases j with _ | i | i
    · simp only [espec, hs, e₀, Sum.elim_inl, jstep_top, jstep_coe]
      simp only [show ¬ (0 : ℝ) ≤ hR p x by linarith, ↓reduceIte]
    · simp only [espec, hs, e₀, Sum.elim_inr, Sum.elim_inl]
      rcases cls_cases hp (min 0 (w.xL i)) ((0 : ℝ) : EReal) ⊥ with
        ⟨y, hy, hyr, he⟩ | ⟨he, hst⟩ | ⟨he, hfar⟩
      · rw [he, jstep_coe, jstep_coe, ← hyr]
        exact ite_one_zero (hm.le_iff_le hy hxr).symm
      · rw [he, jstep_coe, jstep_coe]
        have := hst x hxr
        rw [hs, Side.sign] at this
        exact ite_one_zero ⟨fun h => by linarith, fun h => by linarith⟩
      · rw [he, jstep_bot, jstep_coe]
        have := hfar x hxr
        rw [hs, Side.sign] at this
        simp only [show min 0 (w.xL i) ≤ hR p x by linarith, ↓reduceIte]
    · simp only [espec, hs, e₀, Sum.elim_inr, jstep_top, jstep_coe]
      simp only [show ¬ max 0 (w.xR i) ≤ hR p x from fun h => by
        linarith [le_max_left 0 (w.xR i)], ↓reduceIte]
  · have hx0 := ray_right hs hxr
    have hb0 := ray_right hs hb
    rcases j with _ | i | i
    · simp only [espec, hs, e₀, Sum.elim_inl, jstep_bot, jstep_coe]
      simp only [show (0 : ℝ) ≤ hR p x by linarith, ↓reduceIte]
    · simp only [espec, hs, e₀, Sum.elim_inr, Sum.elim_inl, jstep_bot, jstep_coe]
      simp only [show min 0 (w.xL i) ≤ hR p x from (min_le_left _ _).trans hb0.le, ↓reduceIte]
    · simp only [espec, hs, e₀, Sum.elim_inr]
      rcases cls_cases hp (max 0 (w.xR i)) ((0 : ℝ) : EReal) ⊤ with
        ⟨y, hy, hyr, he⟩ | ⟨he, hst⟩ | ⟨he, hfar⟩
      · rw [he, jstep_coe, jstep_coe, ← hyr]
        exact ite_one_zero (hm.le_iff_le hy hxr).symm
      · rw [he, jstep_coe, jstep_coe]
        have := hst x hxr
        rw [hs, Side.sign] at this
        exact ite_one_zero ⟨fun h => by linarith, fun h => by linarith⟩
      · rw [he, jstep_top, jstep_coe]
        have := hfar x hxr
        rw [hs, Side.sign] at this
        simp only [show ¬ max 0 (w.xR i) ≤ hR p x by linarith, ↓reduceIte]

/-- **The order on the opposite ray** (hypothesis (iii) of `flowData6_of_order`). -/
theorem espec_opp (w : Word) (hp : p.ofChord a.path) :
    ∀ x ∉ p.changes w, x ∉ p.side.ray → ∀ j, jstep (espec w p j) x = oppStep w p.side j := by
  intro x hxc hxr j
  have hx0 : x ≠ 0 := fun h => hxc (h ▸ Set.mem_insert 0 _)
  cases hs : p.side
  · have hx := lt_of_le_of_ne (not_ray_left hs hxr) (Ne.symm hx0)
    rcases j with _ | i | i
    · simp only [espec, hs, oppStep, Sum.elim_inl, jstep_top]
    · simp only [espec, hs, oppStep, Sum.elim_inr, Sum.elim_inl]
      rcases cls_cases hp (min 0 (w.xL i)) ((0 : ℝ) : EReal) ⊥ with
        ⟨y, hy, -, he⟩ | ⟨he, -⟩ | ⟨he, -⟩
      · rw [he, jstep_coe]
        simp only [show y ≤ x by linarith [ray_left hs hy], ↓reduceIte]
      · rw [he, jstep_coe]; simp only [hx.le, ↓reduceIte]
      · rw [he, jstep_bot]
    · simp only [espec, hs, oppStep, Sum.elim_inr, jstep_top]
  · have hx := lt_of_le_of_ne (not_ray_right hs hxr) hx0
    rcases j with _ | i | i
    · simp only [espec, hs, oppStep, Sum.elim_inl, jstep_bot]
    · simp only [espec, hs, oppStep, Sum.elim_inr, Sum.elim_inl, jstep_bot]
    · simp only [espec, hs, oppStep, Sum.elim_inr]
      rcases cls_cases hp (max 0 (w.xR i)) ((0 : ℝ) : EReal) ⊤ with
        ⟨y, hy, -, he⟩ | ⟨he, -⟩ | ⟨he, -⟩
      · rw [he, jstep_coe]
        simp only [show ¬ y ≤ x by linarith [ray_right hs hy], ↓reduceIte]
      · rw [he, jstep_coe]; simp only [show ¬ (0 : ℝ) ≤ x by linarith, ↓reduceIte]
      · rw [he, jstep_top]

/-- **The values of the classified limits** (hypothesis (ii) of `flowData6_of_order`). -/
theorem espec_val (w : Word) (hp : p.ofChord a.path) :
    ∀ j, espec w p j = ⊥ ∨ espec w p j = ⊤ ∨ ∃ y ∈ p.changes w, espec w p j = (y : EReal) := by
  intro j
  have h0 : (0 : ℝ) ∈ p.changes w := Set.mem_insert 0 _
  cases hs : p.side
  · rcases j with _ | i | i
    · simp [espec, hs]
    · simp only [espec, hs, Sum.elim_inr, Sum.elim_inl]
      rcases cls_cases hp (min 0 (w.xL i)) ((0 : ℝ) : EReal) ⊥ with
        ⟨y, hy, hyr, he⟩ | ⟨he, -⟩ | ⟨he, -⟩
      · refine Or.inr (Or.inr ⟨y, Set.mem_insert_of_mem _ ⟨hy, ?_⟩, he⟩)
        have hb := ray_left hs (base_pt hp hy).2
        have hm : min 0 (w.xL i) = w.xL i := by
          rw [hyr] at hb
          exact min_eq_right (by by_contra hc; rw [min_eq_left (by linarith)] at hb; linarith)
        show hR p y ∈ InteractingSLE.forceJumpSet w.xL w.xR
        rw [hyr, hm]
        exact Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, h0, he⟩)
      · exact Or.inl he
    · simp [espec, hs]
  · rcases j with _ | i | i
    · simp [espec, hs]
    · simp [espec, hs]
    · simp only [espec, hs, Sum.elim_inr]
      rcases cls_cases hp (max 0 (w.xR i)) ((0 : ℝ) : EReal) ⊤ with
        ⟨y, hy, hyr, he⟩ | ⟨he, -⟩ | ⟨he, -⟩
      · refine Or.inr (Or.inr ⟨y, Set.mem_insert_of_mem _ ⟨hy, ?_⟩, he⟩)
        have hb := ray_right hs (base_pt hp hy).2
        have hm : max 0 (w.xR i) = w.xR i := by
          rw [hyr] at hb
          exact max_eq_right (by by_contra hc; rw [max_eq_left (by linarith)] at hb; linarith)
        show hR p y ∈ InteractingSLE.forceJumpSet w.xL w.xR
        rw [hyr, hm]
        exact Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, h0, he⟩)
      · exact Or.inr (Or.inl he)

/-- The renormalized jump of the index `j`. -/
abbrev Jr (w : Word) (a : Stage) (p : Pocket) (j : Jx w) (s : ℝ≥0) : EReal :=
  ((lamF a p s * fjumps w (fun _ : Unit => a) () s j + muF a p s : ℝ) : EReal)

/-- **Condition (d) from the limits of the jumps** at the classified values `espec`. -/
theorem flowData6_of_limits (k : ℝ) (w : Word) (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0)
    (hlim : ∀ j, Tendsto (Jr w a p j) (lc a p) (𝓝 (espec w p j))) :
    IGBlueprint.Lib.N4_5ZF.FlowData6 k w a p :=
  flowData6_of_order k w a p (espec w p) hlim (espec_val w hp)
    (espec_side w hp (hR_strictMonoOn hp hgen hs hl hW hW0)) (espec_opp w hp)

end IGBlueprint.Lib.N4_5ZI
