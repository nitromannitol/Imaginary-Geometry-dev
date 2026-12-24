import IGBlueprint.Lib.N78_MzjOpb
import IGBlueprint.Lib.N78_MxlTrn

/-! Node 78.1, `opening`: `ray_support` near the line (`Lib/N78_1Opening.lean` of the other group, team/x2, 85702cb5, l. 1694 to 2575, text and names unchanged but for the new words of
`lensProp`: the lens lies between the translates `k` of the two lines, so `chart_facts` is read for the translated pair) -/

section
/-! `ray_support` with the seed next to its line (78.1, lem:openingmoves). Written by c5; definitions as in
PiecesRaySupport.lean. The chart seed `u` is taken three of its heights away from the vertex and near its own
line; then no route has to be followed: one wall trial at `i` (node 27.1, proved) carried to `u` suffices.
* `placeNear_place`: proved (so `base_of_place` applies unchanged).
* `wall_near`: PROVED, `Lib/N78_1NearWall` (the wall trial of 27.1 read on the ray's limit path).
* `transport_near`: PROVED, `Lib/N78_1Transport`: dilation, and equivalence of the ray's law in a half disk on which the boundary
  values agree.
* `near_good`: PROVED (res-w2, board2/w2/P_nearGood_u.lean), deterministic: the lens chart.
* `place_near`: to replace w1's `place_of_times` (same planar topology, the seed chosen near the line). -/


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3
namespace Exp

end Exp

/-! ### Auxiliaries -/

/-! ### The pieces -/
/-- The chart seed sits next to its own line: its distance to the vertex is at least three heights, the real
points within one height of its foot lie on the own line at the good times, and the half disk of radius `5/2`
heights about the foot stays in the disk of the seed. -/
def placeNear (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  e.side false ≠ e.side true ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    let u := chartSeed e x j
    3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
    (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
      pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
    ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
      (lensOf e x j).project z ∈ Metric.ball (e.seed j) (e.radius j)

theorem placeNear_place (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) (h : placeNear e x I) : place e x I := by
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  obtain ⟨hl, hex, h0, hm, hfar, hside, hown, hball⟩ := h.2.2 j
  have hu : chartSeed e x j ∈ H := (Classical.epsilon_spec (p := fun u => u ∈ H ∧
    (lensOf e x j).liftMap u = e.logSeed j) hex).1
  have him : 0 < (chartSeed e x j).im := hu
  refine ⟨hl, hex, h0, hm, (chartSeed e x j).re, hside, hown _ (by simpa using him), ?_⟩
  set u := chartSeed e x j with hud
  refine ⟨fun t => (u.re : ℂ) + ((1 - t) * u.im : ℝ) * Complex.I, by fun_prop, ?_, by simp, ?_, ?_⟩
  · simp [Complex.re_add_im]
  · intro t ht
    change 0 < ((u.re : ℂ) + (((1 - t) * u.im : ℝ) : ℂ) * Complex.I).im
    simpa using mul_pos (sub_pos.2 ht.2) him
  · intro t ht
    have h1 : 0 ≤ (1 - t) * u.im := mul_nonneg (sub_nonneg.2 ht.2) him.le
    refine hball _ ?_ (by simpa using h1)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h1]
    nlinarith [ht.1, ht.2]

/-- The ray from `u` lands within one height of the foot of `u`, stays in the half disk of radius `5/2` heights
until then, and after some time it is simple and does not return. -/
def nearRay (u : ℂ) (γ : Ray) : Prop :=
  ∃ y : ℝ, |y - u.re| < u.im ∧ Ray.lands hWin u γ (realPt y) ∧
    let α := Ray.limitPath hWin u γ
    α.start = pt u ∧ α.finish = pt (y : ℂ) ∧
      α.openTrace ⊆ pt '' (H ∩ Metric.ball (u.re : ℂ) (5 / 2 * u.im)) ∧
      ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)

/-- The law of one flow ray from `u` in the half plane with mean `m`. -/
def oneRay (q : ℝ) (u : ℂ) (m : ℂ → ℝ) : Measure Ray :=
  (maximal (Seed.flow q 0 0) (around hWin u) (fun w => m (w + u))).map Prod.fst

theorem wall_near (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (c : ℝ) (hc : c = lam q ∨ c = -lam q) :
    0 < maximal (Seed.flow q 0 0) (around hWin Complex.I) (fun _ => c)
      {x | nearRay Complex.I x.1 ∧
        IGBlueprint.Lib.N78_1.LandIdx Complex.I x.1 (if c = lam q then 1 else 0)} :=
  IGBlueprint.Lib.N78_1.wall_near_gap q hq c hc

theorem transport_near (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (L R c : ℝ) (u : ℂ) (hu : u ∈ H) (hu1 : u.im = 1)
    (hfar : 3 * u.im < |u.re|) (hR : 0 < u.re → R = c) (hL : u.re < 0 → L = c) (j : ℤ)
    (h : 0 < maximal (Seed.flow q 0 0) (around hWin Complex.I) (fun _ => c)
      {x | nearRay Complex.I x.1 ∧ IGBlueprint.Lib.N78_1.LandIdx Complex.I x.1 j}) :
    0 < oneRay q u (lensMean L R) {γ | nearRay u γ ∧ IGBlueprint.Lib.N78_1.LandIdx u γ j} :=
  IGBlueprint.Lib.N78_1.transport_near_gap q hq L R c u hu1 hfar hR hL j h

local notation "PL" => IGBlueprint.Lib.N29_1.ProperLine
local notation "Bel" => IGBlueprint.Lib.N29_5Fin.Below
local notation "upS" => IGBlueprint.Lib.N29_1.upSet
local notation "dnS" => IGBlueprint.Lib.N29_1.downSet
local notation "cexp" => Complex.exp

/-! ### Deck translates of the two sides of a line -/

private theorem up_deck {f : ℝ → ℂ} : upS (deck 1 ∘ f) = deck 1 '' upS f := by
  have e : deck 1 ∘ f = fun t => f t + ((fullTurn : ℝ) : ℂ) * Complex.I := by
    funext t; simp [deck]
  have e' : deck 1 = ⇑(IGBlueprint.Lib.N29_1.vshift fullTurn) := by
    funext z; simp [deck, IGBlueprint.Lib.N29_1.vshift_apply]
  rw [e, IGBlueprint.Lib.N29_1.upSet_translate, ← e']

private theorem down_eq {f : ℝ → ℂ} (hf : PL f) : dnS f = (range f ∪ upS f)ᶜ := by
  obtain ⟨-, -, hdis, hcov, -⟩ := hf.sides
  ext z
  constructor
  · rintro h (hr | hu)
    · have : z ∈ (range f)ᶜ := by rw [← hcov]; exact Or.inr h
      exact this hr
    · exact Set.disjoint_left.1 hdis hu h
  · intro h
    have : z ∈ upS f ∪ dnS f := by
      rw [hcov]; exact fun hr => h (Or.inl hr)
    exact this.resolve_left fun hu => h (Or.inr hu)

private theorem down_deck {f : ℝ → ℂ} (hf : PL f) : dnS (deck 1 ∘ f) = deck 1 '' dnS f := by
  have e' : deck 1 = ⇑(IGBlueprint.Lib.N29_1.vshift fullTurn) := by
    funext z; simp [deck, IGBlueprint.Lib.N29_1.vshift_apply]
  rw [down_eq (IGBlueprint.Lib.N29_2.properLine_deck hf 1), down_eq hf, up_deck, range_comp,
    ← image_union, e', Homeomorph.image_compl]

private theorem deck_add (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by
  simp [deck]; ring

private theorem deck_zero' (z : ℂ) : deck 0 z = z := by simp [deck]

private theorem exp_deck (k : ℤ) (z : ℂ) : cexp (deck k z) = cexp z := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  simp only [deck, fullTurn]; push_cast; ring

private theorem exists_deck {w z : ℂ} (h : cexp w = cexp z) : ∃ k : ℤ, w = deck k z := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [hn]; simp only [deck, fullTurn]; push_cast; ring

/-! ### The gap between two neighbouring lines meets no translate of itself or of the lines -/

section Gap

variable {a c : ℝ → ℂ} (ha : PL a) (hC : PL c) (hac : Bel a c) (hcd : Bel c (deck 1 ∘ a))
  (hde : Bel (deck 1 ∘ a) (deck 1 ∘ c))
include ha hac hcd

private theorem up_step {z : ℂ} (hz : z ∈ upS a) : deck 1 z ∈ upS (deck 1 ∘ a) ∧ deck 1 z ∈ upS a := by
  have h : deck 1 z ∈ upS (deck 1 ∘ a) := by rw [up_deck]; exact mem_image_of_mem _ hz
  exact ⟨h, hac.2 (hcd.2 h)⟩

private theorem up_iter {z : ℂ} (hz : z ∈ upS a) (m : ℕ) : deck m z ∈ upS a := by
  induction m with
  | zero => simpa [deck_zero'] using hz
  | succ m ih =>
    have := (up_step ha hac hcd ih).2
    rwa [deck_add, add_comm, ← Nat.cast_one (R := ℤ), ← Nat.cast_add] at this

private theorem gap_exp {w w' : ℂ} (hw : w ∈ upS a ∩ dnS c) (hw' : w' ∈ upS a ∩ dnS c)
    (h : cexp w = cexp w') : w = w' := by
  have key : ∀ (w w' : ℂ), w ∈ upS a ∩ dnS c → w' ∈ upS a ∩ dnS c → ∀ m : ℕ, w = deck (m + 1 : ℕ) w' → False := by
    intro w w' hw hw' m e
    have h1 : w ∈ dnS (deck 1 ∘ a) := hcd.1 hw.2
    rw [down_deck ha] at h1
    obtain ⟨v, hv, hvw⟩ := h1
    have h2 : v = deck m w' := by
      have h3 : deck (-1) (deck 1 v) = deck (-1) (deck (m + 1 : ℕ) w') := by rw [hvw, e]
      rw [deck_add, deck_add] at h3
      have e1 : (-1 : ℤ) + 1 = 0 := by norm_num
      have e2 : (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = m := by push_cast; ring
      rwa [e1, e2, deck_zero'] at h3
    obtain ⟨-, -, hdis, -⟩ := ha.sides
    exact Set.disjoint_left.1 hdis (up_iter ha hac hcd hw'.1 m) (h2 ▸ hv)
  obtain ⟨k, hk⟩ := exists_deck h
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m + 1 : ℕ) := ⟨(-k - 1).toNat, by omega⟩
    refine (key w' w hw' hw m ?_).elim
    rw [← hm, hk, deck_add, neg_add_cancel, deck_zero']
  · rw [hk, h0, deck_zero']
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    exact (key w w' hw hw' m (hm ▸ hk)).elim

include hC hde

private theorem gap_off {w : ℂ} (hw : w ∈ upS a ∩ dnS c) (k : ℤ) (t : ℝ) :
    w ≠ deck k (a t) ∧ w ≠ deck k (c t) := by
  obtain ⟨hUa, hDa, hdisa, hcova, -⟩ := ha.sides
  obtain ⟨hUc, hDc, hdisc, hcovc, -⟩ := hC.sides
  have hra : ∀ z ∈ upS a, z ∉ range a := fun z hz => by
    have : z ∈ (range a)ᶜ := by rw [← hcova]; exact Or.inl hz
    exact this
  have hrc : ∀ z, z ∈ upS c ∨ z ∈ dnS c → z ∉ range c := fun z hz => by
    have : z ∈ (range c)ᶜ := by rw [← hcovc]; exact hz
    exact this
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m + 1 : ℕ) := ⟨(-k - 1).toNat, by omega⟩
    have hback : ∀ z, w = deck k z → z = deck 1 (deck m w) := by
      intro z e
      have e1 : (1 : ℤ) + m = -k := by rw [hm]; push_cast; ring
      rw [deck_add, e1, e, deck_add, neg_add_cancel, deck_zero']
    have h1 := up_step ha hac hcd (up_iter ha hac hcd hw.1 m)
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := hback _ e
      exact hra _ (this ▸ h1.2) ⟨t, rfl⟩
    · have := hback _ e
      exact hrc _ (Or.inl (this ▸ hcd.2 h1.1)) ⟨t, rfl⟩
  · subst h0
    rw [deck_zero', deck_zero']
    exact ⟨fun e => hra w hw.1 ⟨t, e.symm⟩, fun e => hrc w (Or.inr hw.2) ⟨t, e.symm⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have h1 : w ∈ dnS (deck 1 ∘ a) := hcd.1 hw.2
      rw [down_deck ha] at h1
      obtain ⟨v, hv, hvw⟩ := h1
      have h2 : v = deck m (a t) := by
        have h3 : deck (-1) (deck 1 v) = deck (-1) (deck (m + 1 : ℕ) (a t)) := by rw [hvw, e]
        rw [deck_add, deck_add] at h3
        have e1 : (-1 : ℤ) + 1 = 0 := by norm_num
        have e2 : (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = m := by push_cast; ring
        rwa [e1, e2, deck_zero'] at h3
      have hcl : ∀ n : ℕ, deck n (a t) ∈ closure (upS a) := by
        intro n
        have hm' : MapsTo (deck n) (upS a) (upS a) := fun z hz => up_iter ha hac hcd hz n
        have hco : Continuous (deck n) := by unfold deck; fun_prop
        exact hm'.closure hco (ha.subset_closure_sides ⟨t, rfl⟩).1
      exact Set.disjoint_left.1 (hdisa.closure_left hDa) (hcl m) (h2 ▸ hv)
    · have step : ∀ z ∈ dnS c, deck (-1) z ∈ dnS c := by
        intro z hz
        have h1 : z ∈ dnS (deck 1 ∘ c) := (hcd.1.trans hde.1) hz
        rw [down_deck hC] at h1
        obtain ⟨v, hv, rfl⟩ := h1
        rw [deck_add, neg_add_cancel, deck_zero']
        exact hv
      have iter : ∀ n : ℕ, deck (-n) w ∈ dnS c := by
        intro n
        induction n with
        | zero => simpa [deck_zero'] using hw.2
        | succ n ih =>
          have := step _ ih
          rw [deck_add] at this
          have e1 : (-1 : ℤ) + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rwa [e1] at this
      have h1 := iter (m + 1)
      rw [e, deck_add, neg_add_cancel, deck_zero'] at h1
      exact hrc _ (Or.inr h1) ⟨t, rfl⟩

end Gap

/-! ### The chart of a lens -/

private theorem closure_H : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0

/-- The chart of a lens between the walls `a` and `c`: interior in the gap, the two half lines on the walls,
continuity up to the walls, injectivity inside. -/
theorem lens_walls {l : Lens} {a c : Passage} (ha : PL a.pos) (hC : PL c.pos) (hac : Bel a.pos c.pos)
    (hl : l.incident a c) :
    (∀ z ∈ H, l.liftMap z ∈ upS a.pos ∩ dnS c.pos) ∧
    (∀ y : ℝ, 0 < y → ∃ t, l.liftMap y = a.pos t) ∧ (∀ y : ℝ, y < 0 → ∃ t, l.liftMap y = c.pos t) ∧
    ContinuousOn l.liftMap {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} ∧ InjOn l.liftMap H := by
  obtain ⟨hu, hmaps, hcont, hbij, -⟩ := hl.1
  have hH : ∀ z ∈ H, l.chart (pt z) = packed (l.liftMap z) ∧ l.liftMap z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hmaps (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have h1 : l.liftMap z = w := by
      show unpack (l.chart (pt z)) = w
      rw [← e, IGBlueprint.Lib.N29_5.unpack_packed]
    rw [h1]; exact ⟨e.symm, hw⟩
  have hgap : ∀ w ∈ points l.dom, w ∈ a.gapRegion c := by
    intro w hw
    obtain ⟨z, -, hz⟩ := hl.2.1
    rw [hz] at hw
    exact connectedComponentIn_subset _ _ hw
  obtain ⟨s₀, s₁, t₀, t₁, hcell, hen, hex, -⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hC hac hl
  have hs0I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hcell.s0, hcell.slt.le.trans hcell.s1⟩
  have hs1I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.s0.trans hcell.slt.le, hcell.s1⟩
  have ht0I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0, hcell.tlt.le.trans hcell.t1⟩
  have ht1I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0.trans hcell.tlt.le, hcell.t1⟩
  have wall : ∀ (w : Passage) (hw : PL w.pos) (r₀ r₁ : ℝ), r₀ ∈ Icc (0 : ℝ) 1 → r₁ ∈ Icc (0 : ℝ) 1 → r₀ < r₁ →
      ∀ v ∈ (w.packedLine.between (pt (IGBlueprint.Lib.N29_5Fin.lineArc w.pos r₀))
        (pt (IGBlueprint.Lib.N29_5Fin.lineArc w.pos r₁))).openTrace, ∃ t, v = packed (w.pos t) := by
    intro w hw r₀ r₁ h0 h1 h01 v hv
    rw [(IGBlueprint.Lib.N29_5Fin.between_eq hw h0 h1 h01).2] at hv
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hv
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨h0.1.trans_lt hr.1, hr.2.trans_le h1.2⟩
    rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hr']
    exact ⟨_, rfl⟩
  have hR : ∀ y : ℝ, 0 < y → ∃ t, l.chart (pt (y : ℂ)) = packed (a.pos t) := by
    intro y hy
    have h1 : l.chart (pt (y : ℂ)) ∈ bank l.chart Side.right :=
      ⟨pt (y : ℂ), ⟨y, show 0 < Side.sign Side.right * y by simpa [Side.sign] using hy, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.1, hen, hex] at h1
    exact wall a ha s₀ s₁ hs0I hs1I hcell.slt _ h1
  have hL : ∀ y : ℝ, y < 0 → ∃ t, l.chart (pt (y : ℂ)) = packed (c.pos t) := by
    intro y hy
    have h1 : l.chart (pt (y : ℂ)) ∈ bank l.chart Side.left :=
      ⟨pt (y : ℂ), ⟨y, show 0 < Side.sign Side.left * y by simp only [Side.sign]; linarith, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.2, hen, hex, hcell.opening, hcell.closing] at h1
    exact wall c hC t₀ t₁ ht0I ht1I hcell.tlt _ h1
  have lift_of : ∀ (z v : ℂ), l.chart (pt z) = packed v → l.liftMap z = v := fun z v h => by
    show unpack (l.chart (pt z)) = v
    rw [h, IGBlueprint.Lib.N29_5.unpack_packed]
  have hpk : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0}, l.chart (pt z) = packed (l.liftMap z) := by
    rintro z ⟨h0, hne⟩
    rcases h0.lt_or_eq with h | h
    · exact (hH z h).1
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      have hre : z.re ≠ 0 := fun hr => hne (by rw [e, hr, Complex.ofReal_zero])
      rcases lt_or_gt_of_ne hre with hr | hr
      · obtain ⟨t, ht⟩ := hL _ hr
        rw [← e] at ht
        rw [lift_of _ _ ht]; exact ht
      · obtain ⟨t, ht⟩ := hR _ hr
        rw [← e] at ht
        rw [lift_of _ _ ht]; exact ht
  refine ⟨fun z hz => hgap _ (hH z hz).2, fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hR y hy; exact ⟨t, lift_of _ _ ht⟩
  · obtain ⟨t, ht⟩ := hL y hy; exact ⟨t, lift_of _ _ ht⟩
  · have hmt : MapsTo (fun z : ℂ => (pt z : Sph)) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} (closure half) := by
      intro z hz
      have h1 : z ∈ closure H := by rw [closure_H]; exact hz.1
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1)
    have hg : ContinuousOn (fun z : ℂ => l.chart (pt z)) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} :=
      hcont.comp OnePoint.continuous_coe.continuousOn hmt
    have hv : ContinuousOn (fun z : ℂ => value (l.chart (pt z))) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
      intro z hz
      have h1 : ContinuousAt value (l.chart (pt z)) := by
        rw [hpk z hz, IGBlueprint.Lib.N29_5.packed_eq]
        exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
      exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => l.chart (pt w)) h1 (hg z hz)
    have hinv : ContinuousOn IGBlueprint.Lib.N29_5.diaInv IGBlueprint.Lib.N29_5.diamond := by
      have h1 : ContinuousOn (fun w : ℂ => IGBlueprint.Lib.N29_5.unsq w.re) IGBlueprint.Lib.N29_5.diamond :=
        IGBlueprint.Lib.N29_5.continuousOn_unsq.comp Complex.continuous_re.continuousOn
          fun w hw => abs_lt.1 (IGBlueprint.Lib.N29_5.diamond_re hw)
      have h2 : ContinuousOn (fun w : ℂ => w.im / (1 - |w.re|)) IGBlueprint.Lib.N29_5.diamond :=
        Complex.continuous_im.continuousOn.div
          (continuousOn_const.sub Complex.continuous_re.abs.continuousOn)
          fun w hw => (sub_pos.2 (IGBlueprint.Lib.N29_5.diamond_re hw)).ne'
      have h3 : ContinuousOn (fun w : ℂ => IGBlueprint.Lib.N29_5.unsq (w.im / (1 - |w.re|)))
          IGBlueprint.Lib.N29_5.diamond :=
        IGBlueprint.Lib.N29_5.continuousOn_unsq.comp h2
          fun w hw => abs_lt.1 (IGBlueprint.Lib.N29_5.diamond_ratio hw)
      have h4 : ContinuousOn (fun w : ℂ => (IGBlueprint.Lib.N29_5.unsq w.re : ℂ) +
          (IGBlueprint.Lib.N29_5.unsq (w.im / (1 - |w.re|)) : ℂ) * Complex.I) IGBlueprint.Lib.N29_5.diamond :=
        (Complex.continuous_ofReal.comp_continuousOn h1).add
          ((Complex.continuous_ofReal.comp_continuousOn h3).mul continuousOn_const)
      refine h4.congr fun w _ => ?_
      apply Complex.ext <;> simp [IGBlueprint.Lib.N29_5.diaInv]
    have hval : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0},
        value (l.chart (pt z)) = IGBlueprint.Lib.N29_5.dia (l.liftMap z) := fun z hz => by
      rw [hpk z hz, IGBlueprint.Lib.N29_5.packed_eq]; rfl
    refine (hinv.comp hv fun z hz => ?_).congr fun z hz => ?_
    · show value (l.chart (pt z)) ∈ _
      rw [hval z hz]; exact IGBlueprint.Lib.N29_5.dia_mem _
    · show _ = IGBlueprint.Lib.N29_5.diaInv (value (l.chart (pt z)))
      rw [hval z hz, IGBlueprint.Lib.N29_5.diaInv_dia]
  · intro z hz w hw h
    have h1 : l.chart (pt z) = l.chart (pt w) := by rw [(hH z hz).1, (hH w hw).1, h]
    have h2 := hbij.injOn (subset_closure (show pt z ∈ half from ⟨z, hz, rfl⟩))
      (subset_closure (show pt w ∈ half from ⟨w, hw, rfl⟩)) h1
    exact OnePoint.coe_injective h2

/-! ### The times of a lifted line -/

private theorem lift_times {a : Passage} {X : Curve} (h : a.lifts X) :
    (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, X.run s = pt (cexp (a.pos t))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, X.run s = pt 0 ∨ X.run s = pole ∨ ∃ t, X.run s = pt (cexp (a.pos t))) := by
  have e : X = Curve.ofFun (IGBlueprint.Lib.N77_0.proj a.pos) := by
    rw [← h.2, IGBlueprint.Lib.N77_0.map_expPacked h.1]
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked (IGBlueprint.Lib.N77_0.continuousOn_proj h.1)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, X.run (ψ u) = IGBlueprint.Lib.N77_0.proj a.pos u := fun u hu => by
    rw [e]; exact hψ.run u hu
  refine ⟨fun t => ?_, fun s hs => ?_⟩
  · have hu := Ioo_subset_Icc_self (IGBlueprint.Lib.N29_5.logistic_mem t)
    refine ⟨_, hψ.maps hu, ?_⟩
    rw [hrun _ hu, IGBlueprint.Lib.N77_0.proj_mem _ (IGBlueprint.Lib.N29_5.logistic_mem t),
      IGBlueprint.Lib.N29_5.logit_logistic]
  · obtain ⟨u, hu, rfl⟩ := hψ.surj hs
    rw [hrun u hu]
    rcases IGBlueprint.Lib.N29_5Fin.Icc_cases hu with rfl | rfl | hu'
    · exact Or.inl (IGBlueprint.Lib.N77_0.proj_zero _)
    · exact Or.inr (Or.inl (IGBlueprint.Lib.N77_0.proj_one _))
    · exact Or.inr (Or.inr ⟨_, IGBlueprint.Lib.N77_0.proj_mem _ hu'⟩)

/-! ### The lens chart of an experiment -/

/-- Everything the chart of the lens of the colour `j` does, up to its own line. -/
theorem chart_facts {x : DirectedPair} (hord : orderedLifts (liftA x) (liftB x) x) (e : Exp) (j : Bool)
    (hl : ∃ l, lensProp e x j l) (hex : ∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j)
    (hseed : e.seed j ≠ 0) :
    (chartSeed e x j ∈ H ∧ (lensOf e x j).project (chartSeed e x j) = e.seed j) ∧
    ContinuousOn (lensOf e x j).project {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} ∧
    InjOn (lensOf e x j).project H ∧
    (∀ z ∈ H, pt ((lensOf e x j).project z) ∉ x.1.trace ∪ x.2.trace) ∧
    (∀ y : ℝ, (if e.side j ≠ j then 0 < y else y < 0) →
      ∃ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt ((lensOf e x j).project (y : ℂ))) ∧
    (∀ y : ℝ, y ≠ 0 → ∀ z ∈ H, (lensOf e x j).project z ≠ (lensOf e x j).project (y : ℂ)) := by
  have hspec : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hl
  have hcs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) hex
  set l := lensOf e x j with hld
  obtain ⟨⟨k, hk⟩, -⟩ := hspec
  rw [show k + 1 = 1 + k from add_comm _ _, ← IGBlueprint.Lib.N78_Mxl.translate_translate] at hk
  obtain ⟨hA, hB, hi⟩ := IGBlueprint.Lib.N78_Mxl.ordered_translate hord k
  have e0 : ∀ a : Passage, a.translate 0 = a := fun a => by
    have h : ∀ t, deck 0 (a.pos t) = a.pos t := fun t => by simp [deck]
    cases a
    simp only [Passage.translate, Function.comp_def, h]
  have h0 := hi 0
  have h1 := hi 1
  dsimp only at h0 h1
  rw [e0, e0, zero_add] at h0
  set A := (liftA x).translate k with hAd
  set B := (liftB x).translate k with hBd
  have lAB : Bel A.pos B.pos := ⟨h0.1.1, h0.1.2.1⟩
  have lBC : Bel B.pos (deck 1 ∘ A.pos) := ⟨h0.2.1.1, h0.2.1.2.1⟩
  have lCD : Bel (deck 1 ∘ A.pos) (deck 1 ∘ B.pos) := ⟨h1.1.1, h1.1.2.1⟩
  have hPA : PL A.pos := IGBlueprint.Lib.N29_5.properLine_of_line hA.1
  have hPB : PL B.pos := IGBlueprint.Lib.N29_5.properLine_of_line hB.1
  have hPC : PL (A.translate 1).pos := IGBlueprint.Lib.N29_2.properLine_deck hPA 1
  have lDE : Bel (deck 1 ∘ B.pos) (deck 1 ∘ (A.translate 1).pos) :=
    ⟨by rw [down_deck hPB, down_deck hPC]; exact image_mono lBC.1,
      by rw [up_deck, up_deck]; exact image_mono lBC.2⟩
  have LA := lift_times hA
  have LB := lift_times hB
  -- the walls, whichever side
  obtain ⟨a, c, ha, hC, hac, hcd, hde, hinc, hAB, hown⟩ :
      ∃ a c : Passage, PL a.pos ∧ PL c.pos ∧ Bel a.pos c.pos ∧ Bel c.pos (deck 1 ∘ a.pos) ∧
        Bel (deck 1 ∘ a.pos) (deck 1 ∘ c.pos) ∧ l.incident a c ∧
        (∀ w, (∀ (k : ℤ) (t : ℝ), w ≠ deck k (a.pos t) ∧ w ≠ deck k (c.pos t)) →
          ∀ t, cexp w ≠ cexp (A.pos t) ∧ cexp w ≠ cexp (B.pos t)) ∧
        (∀ y : ℝ, (if e.side j ≠ j then 0 < y else y < 0) → ∀ (w : ℂ),
          (0 < y → ∃ t, w = a.pos t) → (y < 0 → ∃ t, w = c.pos t) →
          ∃ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt (cexp w)) := by
    have off : ∀ (w z : ℂ), (∀ k : ℤ, w ≠ deck k z) → cexp w ≠ cexp z := fun w z h he => by
      obtain ⟨k, hk⟩ := exists_deck he
      exact h k hk
    have hspec1 := hk
    cases hs : e.side j
    · rw [hs, if_neg Bool.false_ne_true] at hspec1
      refine ⟨B, A.translate 1, hPB, hPC, lBC, lCD, lDE, hspec1, fun w h t => ?_, fun y hy w hp hn => ?_⟩
      · refine ⟨off _ _ fun k hk => (h (k - 1) t).2 ?_, off _ _ fun k => (h k t).1⟩
        show w = deck (k - 1) (deck 1 (A.pos t))
        rw [deck_add, sub_add_cancel]; exact hk
      · cases j
        · rw [if_neg (by decide)] at hy
          obtain ⟨t, rfl⟩ := hn hy
          obtain ⟨s, hs', h⟩ := LA.1 t
          refine ⟨s, hs', ?_⟩
          show x.1.run s = pt (cexp (deck 1 (A.pos t)))
          rw [exp_deck]; exact h
        · rw [if_pos (by decide)] at hy
          obtain ⟨t, rfl⟩ := hp hy
          exact LB.1 t
    · rw [hs, if_pos rfl] at hspec1
      refine ⟨A, B, hPA, hPB, lAB, lBC, lCD, hspec1,
        fun w h t => ⟨off _ _ fun k => (h k t).1, off _ _ fun k => (h k t).2⟩, fun y hy w hp hn => ?_⟩
      cases j
      · rw [if_pos (by decide)] at hy
        obtain ⟨t, rfl⟩ := hp hy
        exact LA.1 t
      · rw [if_neg (by decide)] at hy
        obtain ⟨t, rfl⟩ := hn hy
        exact LB.1 t
  obtain ⟨W1, W2, W3, W4, W5⟩ := lens_walls ha hC hac hinc
  have hproj : ∀ z, l.project z = cexp (l.liftMap z) := fun _ => rfl
  have hoff : ∀ z ∈ H, ∀ (k : ℤ) (t : ℝ), l.liftMap z ≠ deck k (a.pos t) ∧ l.liftMap z ≠ deck k (c.pos t) :=
    fun z hz => gap_off ha hC hac hcd hde (W1 z hz)
  refine ⟨⟨hcs.1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h : e.logSeed j = deck (e.2.2.2.1 j) (Complex.log (e.seed j)) := by
      unfold Exp.logSeed deck
      push_cast
      ring
    rw [hproj, hcs.2, h, exp_deck, Complex.exp_log hseed]
  · exact Complex.continuous_exp.comp_continuousOn W4
  · intro z hz w hw h
    rw [hproj, hproj] at h
    exact W5 hz hw (gap_exp ha hac hcd (W1 z hz) (W1 w hw) h)
  · intro z hz
    have hne := hAB _ (hoff z hz)
    have key : ∀ (X : Curve) (w : ℝ → ℂ), (∀ s ∈ Icc (0 : ℝ) 1, X.run s = pt 0 ∨ X.run s = pole ∨
        ∃ t, X.run s = pt (cexp (w t))) → (∀ t, cexp (l.liftMap z) ≠ cexp (w t)) →
        pt (l.project z) ∉ X.trace := by
      rintro X w hX hw ⟨s, hs, h⟩
      rcases hX s hs with h' | h' | ⟨t, h'⟩
      · rw [h'] at h
        exact Complex.exp_ne_zero _ (OnePoint.coe_injective h).symm
      · rw [h'] at h
        exact OnePoint.infty_ne_coe _ h
      · rw [h'] at h
        exact hw t (OnePoint.coe_injective h).symm
    rintro (h | h)
    · exact key x.1 A.pos LA.2 (fun t => (hne t).1) h
    · exact key x.2 B.pos LB.2 (fun t => (hne t).2) h
  · intro y hy
    exact hown y hy _ (W2 y) (W3 y)
  · intro y hy z hz h
    rw [hproj, hproj] at h
    obtain ⟨k, hk⟩ := exists_deck h
    rcases lt_or_gt_of_ne hy with hy | hy
    · obtain ⟨t, ht⟩ := W3 y hy
      exact (hoff z hz k t).2 (by rw [hk, ht])
    · obtain ⟨t, ht⟩ := W2 y hy
      exact (hoff z hz k t).1 (by rw [hk, ht])

/-- A thin tube about a route to the own line stays in the disk, and its feet are visited at the good times. -/
theorem tube_facts {x : DirectedPair} (hord : orderedLifts (liftA x) (liftB x) x) (e : Exp)
    (I : Bool → ℚ × ℚ) (hI : goodTimes x I) (j : Bool) (hl : ∃ l, lensProp e x j l)
    (hex : ∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) (hseed : e.seed j ≠ 0) (y : ℝ) (c : ℝ → ℂ)
    (hy : if e.side j ≠ j then 0 < y else y < 0)
    (hown : ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a)
    (hc : Continuous c) (h1 : c 1 = (y : ℂ)) (hH : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ H)
    (hball : ∀ t ∈ unitInterval, (lensOf e x j).project (c t) ∈ Metric.ball (e.seed j) (e.radius j)) :
    ∃ δ > 0, (∀ z : ℂ, 0 ≤ z.im → (∃ t ∈ unitInterval, dist z (c t) < δ) →
        z ≠ 0 ∧ (lensOf e x j).project z ∈ Metric.ball (e.seed j) (e.radius j)) ∧
      ∀ y' : ℝ, |y' - y| < δ → (if e.side j ≠ j then 0 < y' else y' < 0) ∧
        ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y' : ℂ)) = (pr x j).run a := by
  obtain ⟨-, hcont, -, -, hline, -⟩ := chart_facts hord e j hl hex hseed
  set l := lensOf e x j with hld
  have hy0 : y ≠ 0 := by
    split at hy
    · exact hy.ne'
    · exact hy.ne
  set W : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} with hW
  obtain ⟨O, hO, hOW⟩ := continuousOn_iff'.1 hcont (Metric.ball (e.seed j) (e.radius j)) Metric.isOpen_ball
  have hK : IsCompact (c '' unitInterval) := isCompact_Icc.image hc
  have hKW : c '' unitInterval ⊆ O ∩ {0}ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have hw : c t ∈ W := by
      rcases ht.2.lt_or_eq with h | h
      · have h' : 0 < (c t).im := hH t ⟨ht.1, h⟩
        exact ⟨h'.le, fun h0 => by rw [h0] at h'; simp at h'⟩
      · rw [h, h1]
        exact ⟨by simp, by exact_mod_cast hy0⟩
    have h2 : c t ∈ l.project ⁻¹' Metric.ball (e.seed j) (e.radius j) ∩ W := ⟨hball t ht, hw⟩
    rw [hOW] at h2
    exact ⟨h2.1, hw.2⟩
  obtain ⟨δ₁, hδ₁, hsub⟩ := hK.exists_thickening_subset_open (hO.inter isOpen_compl_singleton) hKW
  -- times near the foot
  obtain ⟨a, haI, ha⟩ := hown
  set m : Bool → ℝ := fun k => if k = j then a else (((I k).1 : ℝ) + ((I k).2 : ℝ)) / 2 with hm
  have hmI : ∀ k, m k ∈ Ioo ((I k).1 : ℝ) (I k).2 := fun k => by
    by_cases hk : k = j
    · simp only [hm, if_pos hk]; rw [hk]; exact haI
    · simp only [hm, if_neg hk]
      have := (hI.1 k).2.1
      constructor <;> linarith
  have htimes := (hI.2 m hmI j).1
  have hmj : m j = a := by simp [hm]
  rw [hmj] at htimes
  set K := (pr x j).run '' (unitInterval \ Ioo ((I j).1 : ℝ) (I j).2) with hKd
  have hKc : IsClosed K := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
    ((IGBlueprint.Lib.N1_2.continuousOn_run _).mono sdiff_subset)).isClosed
  have hzK : l.project (y : ℂ) ∈ (fun w : ℂ => (pt w : Sph)) ⁻¹' Kᶜ := by
    rintro ⟨s, hs, hsz⟩
    have h2 : s ∈ (pr x j).times ((pr x j).run a) := ⟨hs.1, hsz.trans ha⟩
    rw [htimes, mem_singleton_iff] at h2
    exact hs.2 (h2 ▸ haI)
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage OnePoint.continuous_coe) _ hzK
  have hyW : ∀ᶠ y' : ℝ in 𝓝 y, (y' : ℂ) ∈ W := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with y' hy'
    exact ⟨by simp, by exact_mod_cast hy'⟩
  have hca : ∀ᶠ y' : ℝ in 𝓝 y, dist (l.project (y' : ℂ)) (l.project (y : ℂ)) < ε := by
    have h2 : Tendsto (fun y' : ℝ => (y' : ℂ)) (𝓝 y) (𝓝[W] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto _, hyW⟩
    have h3 := (hcont (y : ℂ) ⟨by simp, by exact_mod_cast hy0⟩).tendsto.comp h2
    exact Metric.tendsto_nhds.1 h3 ε hε
  obtain ⟨δ₂, hδ₂, hδ₂b⟩ := Metric.eventually_nhds_iff.1 hca
  refine ⟨min δ₁ (min δ₂ |y|), lt_min hδ₁ (lt_min hδ₂ (abs_pos.2 hy0)), fun z hz ht => ?_, fun y' hy' => ?_⟩
  · obtain ⟨t, ht, hd⟩ := ht
    have h2 : z ∈ O ∩ {0}ᶜ := hsub (Metric.mem_thickening_iff.2
      ⟨c t, mem_image_of_mem _ ht, hd.trans_le (min_le_left _ _)⟩)
    have h3 : z ∈ O ∩ W := ⟨h2.1, hz, h2.2⟩
    rw [← hOW] at h3
    exact ⟨h2.2, h3.1⟩
  · have h2 : |y' - y| < |y| := hy'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hs : if e.side j ≠ j then 0 < y' else y' < 0 := by
      rw [abs_lt] at h2
      split at hy
      · rename_i h
        rw [if_pos h]; rw [abs_of_pos hy] at h2; linarith [h2.1]
      · rename_i h
        rw [if_neg h]; rw [abs_of_neg hy] at h2; linarith [h2.2]
    refine ⟨hs, ?_⟩
    obtain ⟨s, hs01, hsr⟩ := hline y' hs
    have h3 : dist (l.project (y' : ℂ)) (l.project (y : ℂ)) < ε := by
      refine hδ₂b ?_
      rw [Real.dist_eq]
      exact hy'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    refine ⟨s, ?_, hsr.symm⟩
    by_contra hcon
    exact hεb h3 ⟨s, ⟨hs01, hcon⟩, hsr⟩

variable (p : PairParameters) (P : Measure DirectedPair)

theorem near_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, ∀ (e : Exp) (I : Bool → ℚ × ℚ), goodTimes x I → placeNear e x I → ∀ (j : Bool) (γ : Ray),
      nearRay (chartSeed e x j) γ →
      IGBlueprint.Lib.N78_1.LandIdx (chartSeed e x j) γ (if e.side j ≠ j then 0 else 1) →
      rayGood e x I j γ := by
  filter_upwards [IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP] with x hord e I _ hpl j γ hγ hli
  change orderedLifts (liftA x) (liftB x) x at hord
  obtain ⟨hl, hex, h0, -, hfar, hside, hown, hball⟩ := hpl.2.2 j
  obtain ⟨⟨hu, hΦu⟩, hcont, hinj, hoff, -, hsep⟩ := chart_facts hord e j hl hex h0
  obtain ⟨y, hyu, hlands, hstart, hfin, hopen, σ, hσ, hsimp, hdisj⟩ := hγ
  set u := chartSeed e x j with hud
  have huim : 0 < u.im := hu
  have hsign : if e.side j ≠ j then 0 < y else y < 0 := by
    rw [abs_lt] at hyu
    split at hside
    · rename_i h
      rw [if_pos h]; rw [abs_of_pos hside] at hfar; linarith [hyu.1]
    · rename_i h
      rw [if_neg h]; rw [abs_of_neg hside] at hfar; linarith [hyu.2]
  have hy0 : y ≠ 0 := by
    split at hsign
    · exact hsign.ne'
    · exact hsign.ne
  set l := lensOf e x j with hld
  set Φ := l.project with hΦ
  set α := Ray.limitPath hWin u γ with hα
  set v : ℝ → ℂ := fun s => value (α.run s) with hv
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv0 : α.run 0 = pt u := hstart
  have hv1 : α.run 1 = pt (y : ℂ) := hfin
  have hmid : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ z ∈ H ∩ Metric.ball (u.re : ℂ) (5 / 2 * u.im), α.run s = pt z := by
    intro s hs
    obtain ⟨z, hz, h⟩ := hopen (mem_image_of_mem _ hs)
    exact ⟨z, hz, h.symm⟩
  -- every point before the end is inside the half disk
  have hin : ∀ s ∈ Ico (0 : ℝ) 1, α.run s = pt (v s) ∧ v s ∈ H ∧ Φ (v s) ∈ Metric.ball (e.seed j) (e.radius j) ∨
      s = 0 ∧ α.run s = pt (v s) ∧ v s = u := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · refine Or.inr ⟨h.symm, ?_, ?_⟩
      · have : v s = u := by simp only [hv, ← h, hv0]; rfl
        rw [this, ← h]; exact hv0
      · simp only [hv, ← h, hv0]; rfl
    · obtain ⟨z, ⟨hz, hzb⟩, hr⟩ := hmid s ⟨h, hs.2⟩
      have hvz : v s = z := by simp only [hv, hr]; rfl
      refine Or.inl ⟨by rw [hvz]; exact hr, by rw [hvz]; exact hz, ?_⟩
      rw [hvz]
      refine hball z ?_ (show 0 < z.im from hz).le
      rw [Metric.mem_ball, dist_eq_norm] at hzb
      exact hzb.le
  have hvH : ∀ s ∈ Ico (0 : ℝ) 1, α.run s = pt (v s) ∧ v s ∈ H := by
    intro s hs
    rcases hin s hs with h | ⟨-, h, h'⟩
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h, h' ▸ hu⟩
  have hv1' : v 1 = (y : ℂ) := by simp only [hv, hv1]; rfl
  have hrv : ∀ s ∈ Icc (0 : ℝ) 1, α.run s = pt (v s) ∧ v s ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
    intro s hs
    rcases hs.2.lt_or_eq with h | h
    · obtain ⟨h1, h2⟩ := hvH s ⟨hs.1, h⟩
      have h3 : 0 < (v s).im := h2
      exact ⟨h1, h3.le, fun h4 => by rw [h4] at h3; simp at h3⟩
    · rw [h, hv1']
      exact ⟨hv1, by simp, by exact_mod_cast hy0⟩
  set F : ℝ → Sph := atInfinity Φ ∘ α.run with hF
  have hFv : ∀ s ∈ Icc (0 : ℝ) 1, F s = pt (Φ (v s)) := by
    intro s hs
    show atInfinity Φ (α.run s) = _
    rw [(hrv s hs).1]; rfl
  have hvc : ContinuousOn v (Icc 0 1) := by
    intro s hs
    have h1 : ContinuousAt value (α.run s) := by
      rw [(hrv s hs).1]
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
    exact h1.comp_continuousWithinAt (IGBlueprint.Lib.N1_2.continuousOn_run α s hs)
  have hFc : ContinuousOn F (Icc 0 1) :=
    (OnePoint.continuous_coe.comp_continuousOn (hcont.comp hvc fun s hs => (hrv s hs).2)).congr hFv
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hFc
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, (auxPath e x j γ).run (φ s) = F s := hφ.run
  have hφ0 : φ 0 = 0 := hφ.toClk.zero
  have hφ1 : φ 1 = 1 := hφ.toClk.one
  have hfinish : (auxPath e x j γ).finish = pt (Φ (y : ℂ)) := by
    show (auxPath e x j γ).run 1 = _
    have h := hrun 1 h11
    rw [hφ1] at h
    rw [h, hFv 1 h11, hv1']
  -- the point of the own line is not the image of an inside point
  have hne1 : ∀ s ∈ Ico (0 : ℝ) 1, F s ≠ F 1 := by
    intro s hs h
    rw [hFv s (Ico_subset_Icc_self hs), hFv 1 h11, hv1'] at h
    exact hsep y hy0 _ (hvH s hs).2 (OnePoint.coe_injective h)
  have hFin : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, F s = F t → α.run s = α.run t := by
    intro s hs t ht h
    rw [hFv s (Ico_subset_Icc_self hs), hFv t (Ico_subset_Icc_self ht)] at h
    rw [(hvH s hs).1, (hvH t ht).1, hinj (hvH s hs).2 (hvH t ht).2 (OnePoint.coe_injective h)]
  have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ
  have hsub1 : Icc σ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hσ.1.le le_rfl
  have hFinj : InjOn F (Icc σ 1) := by
    intro s hs t ht h
    rcases hs.2.lt_or_eq with hs1 | hs1
    · rcases ht.2.lt_or_eq with ht1 | ht1
      · exact hsimp hs ht (hFin s ⟨(hsub1 hs).1, hs1⟩ t ⟨(hsub1 ht).1, ht1⟩ h)
      · exact absurd (ht1 ▸ h) (hne1 s ⟨(hsub1 hs).1, hs1⟩)
    · rcases ht.2.lt_or_eq with ht1 | ht1
      · exact absurd (hs1 ▸ h.symm) (hne1 t ⟨(hsub1 ht).1, ht1⟩)
      · rw [hs1, ht1]
  have hFdis : ∀ s ∈ Ico 0 σ, ∀ t ∈ Icc σ 1, F s ≠ F t := by
    intro s hs t ht h
    have hs1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hσ.2⟩
    rcases ht.2.lt_or_eq with ht1 | ht1
    · exact Set.disjoint_left.1 hdisj (mem_image_of_mem _ hs)
        ⟨t, ht, (hFin s hs1 t ⟨(hsub1 ht).1, ht1⟩ h).symm⟩
    · exact hne1 s hs1 (ht1 ▸ h)
  have hσ1 : σ ∈ Icc σ 1 := ⟨le_rfl, hσ.2.le⟩
  have h1σ : (1 : ℝ) ∈ Icc σ 1 := ⟨hσ.2.le, le_rfl⟩
  have h0σ : (0 : ℝ) ∈ Ico 0 σ := ⟨le_rfl, hσ.1⟩
  have hφσ : φ σ ∈ Ioo (0 : ℝ) 1 := by
    have h := hφ.maps hσI
    refine ⟨lt_of_le_of_ne h.1 fun h' => ?_, lt_of_le_of_ne h.2 fun h' => ?_⟩
    · have h2 := hrun σ hσI
      rw [← h', ← hφ0, hrun 0 h01] at h2
      exact hFdis 0 h0σ σ hσ1 h2
    · have h2 := hrun σ hσI
      rw [h', ← hφ1, hrun 1 h11] at h2
      exact hσ.2.ne (hFinj hσ1 h1σ h2.symm)
  have hback : ∀ r ∈ Icc (φ σ) 1, ∃ s ∈ Icc σ 1, φ s = r := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := hφ.surj (show r ∈ Icc (0 : ℝ) 1 from ⟨hφσ.1.le.trans hr.1, hr.2⟩)
    rcases le_or_gt σ s with h | h
    · exact ⟨s, ⟨h, hs.2⟩, rfl⟩
    · exact ⟨σ, hσ1, le_antisymm hr.1 (hφ.mono hs hσI h.le)⟩
  have hfore : ∀ r ∈ Ico 0 (φ σ), ∃ s ∈ Ico 0 σ, φ s = r := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := hφ.surj (show r ∈ Icc (0 : ℝ) 1 from ⟨hr.1, (hr.2.trans hφσ.2).le⟩)
    refine ⟨s, ⟨hs.1, not_le.1 fun h => ?_⟩, rfl⟩
    exact absurd (hφ.mono hσI hs h) (not_le.2 hr.2)
  refine ⟨y, ⟨hsign, hlands⟩, hown y hyu, hfinish, ⟨φ σ, hφσ, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr r' hr' h
    obtain ⟨s, hs, rfl⟩ := hback r hr
    obtain ⟨t, ht, rfl⟩ := hback r' hr'
    rw [hrun s (hsub1 hs), hrun t (hsub1 ht)] at h
    rw [hFinj hs ht h]
  · rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', h⟩
    obtain ⟨s, hs, rfl⟩ := hfore r hr
    obtain ⟨t, ht, rfl⟩ := hback r' hr'
    rw [hrun t (hsub1 ht), hrun s ⟨hs.1, hs.2.le.trans hσ.2.le⟩] at h
    exact hFdis s hs t ht h.symm
  · show (auxPath e x j γ).run 0 = _
    have h := hrun 0 h01
    rw [hφ0] at h
    have : v 0 = u := by simp only [hv, hv0]; rfl
    rw [h, hFv 0 h01, this, hΦu]
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj (Ioo_subset_Icc_self hr)
    have hs0 : s ≠ 0 := fun h => by rw [h, hφ0] at hr; exact hr.1.ne' rfl
    have hs1 : s ≠ 1 := fun h => by rw [h, hφ1] at hr; exact hr.2.ne rfl
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    rcases hin s hs' with h | h
    · rw [hrun s hs, hFv s hs]
      refine mem_image_of_mem pt ?_
      show Φ (v s) ∈ interior (Metric.ball (e.seed j) (e.radius j))
      rw [Metric.isOpen_ball.interior_eq]
      exact h.2.2
    · exact absurd h.1 hs0
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨r, hr, rfl⟩, hnf⟩ htr
    obtain ⟨s, hs, rfl⟩ := hφ.surj hr
    have hs1 : s ≠ 1 := fun h => hnf (by rw [h, hφ1]; rfl)
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    rw [hrun s hs, hFv s hs] at htr
    exact hoff _ (hvH s hs').2 htr
  · refine hball _ ?_ (by simp)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_nonneg (y - u.re)]
  · intro y' hy'
    have e' : (if e.side j ≠ j then (0:ℤ) else 1) = if 0 < y' then 0 else 1 := by
      have hs := hy'.1
      split at hs
      · rename_i h
        rw [if_pos h, if_pos hs]
      · rename_i h
        rw [if_neg h, if_neg (not_lt.2 hs.le)]
    rw [← e']
    exact hli y' hy'.2


theorem flow_ray_prob (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (L R b : ℝ) (u : ℂ) (hu : u ∈ H) :
    IsProbabilityMeasure ((maximal (Seed.flow q 0 0) (around hWin u)
      (fun w => lensMean L R (w + u) + b)).map Prod.fst) := by
  have hk : flowing q := ⟨hq.1, hq.2⟩
  have hm : Harmonic (points hWin) (lensMean L R) := by
    intro z hz
    have h := (Lib.N7_4.harmonicOnNhd_arg_H z hz).const_smul (c := (L - R) / π)
    have h2 := (InnerProductSpace.harmonicAt_const (x := z) R).add h
    have e : lensMean L R = (fun _ => R) + ((L - R) / π) • fun w : ℂ => w.arg := by
      funext w
      simp [lensMean, div_mul_eq_mul_div, mul_div_assoc]
    rw [e]; exact h2
  have hc : IsConnected (points hWin) :=
    ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hU := Lib.N30_2Around.properData_around (U := hWin) (z := u) b Lib.N6_4Fin.greenian_hWin
    Lib.N27_1.hWin_ne_top hc hm hu
  have := Lib.N27_1.isProb_maximal Lib.N30_2Fin.h22 (Lib.N27_1.flow_good' hk) hU
  exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The merging value on the landing side, in all four cases. -/
theorem wall_vals (p : PairParameters) (h : chi p.q ≠ 0) (t j : Bool) :
    (t ≠ j → bankR p t + rayAngle p t j * chi p.q = -lam p.q) ∧
    (¬ t ≠ j → bankL p t + rayAngle p t j * chi p.q = lam p.q) := by
  cases t <;> cases j <;> simp [bankR, bankL, rayAngle] <;> field_simp <;> ring

theorem ray_support (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, ∀ (e : Exp) (I : Bool → ℚ × ℚ), goodTimes x I → placeNear e x I →
      ∀ j : Bool, 0 < auxLaw p e x j {γ | rayGood e x I j γ} := by
  filter_upwards [near_good p P hp hP u hu] with x hx
  intro e I hg hpl j
  obtain ⟨hl, hex, -, -, hfar, hside, -, -⟩ := hpl.2.2 j
  have hu : chartSeed e x j ∈ H := (Classical.epsilon_spec (p := fun u => u ∈ H ∧
    (lensOf e x j).liftMap u = e.logSeed j) hex).1
  have hu1 : (chartSeed e x j).im = 1 := by
    have h1 := Classical.epsilon_spec (p := lensProp e x j) hl
    obtain ⟨⟨_, hinc⟩, ⟨u', hu'H, hu'1, hu'⟩, -⟩ := h1
    have hv : (lensOf e x j).valid := by
      split at hinc
      · exact hinc.1
      · exact hinc.1
    have h2 := (Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) hex).2
    have h3 : chartSeed e x j = u' :=
      IGBlueprint.Lib.N34_4.liftMap_injOn hv hu hu'H (h2.trans hu'.symm)
    rw [h3]; exact hu'1
  set b := rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ with hb
  set L := bankL p (e.side j) + b with hLdef
  set R := bankR p (e.side j) + b with hRdef
  have hmean : (fun w => lensMean (bankL p (e.side j)) (bankR p (e.side j)) (w + chartSeed e x j) + b) =
      fun w => lensMean L R (w + chartSeed e x j) := by
    funext w
    simp only [lensMean, hLdef, hRdef]
    ring
  have hchi : chi p.q ≠ 0 := by
    have h1 : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    have h2 : Real.sqrt p.q < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hp.1.2
    have h3 : 0 < 2 / Real.sqrt p.q - Real.sqrt p.q / 2 := by
      rw [sub_pos, div_lt_div_iff₀ (by norm_num) h1]; nlinarith
    exact h3.ne'
  have hσ : (Seed.flow p.q 0 0).σ = chi p.q := by
    rfl
  have hprob : IsProbabilityMeasure (flowRayLaw p e x j) := flow_ray_prob p.q hp.1 _ _ _ _ hu
  have haux : auxLaw p e x j = flowRayLaw p e x j := if_pos ⟨hl, hprob⟩
  have hflow : flowRayLaw p e x j = (maximal (Seed.flow p.q 0 0) (around hWin (chartSeed e x j))
      (fun w => lensMean L R (w + chartSeed e x j))).map Prod.fst := by
    rw [← hmean]; rfl
  set u := chartSeed e x j with hud
  have him : 0 < u.im := hu
  set c : ℝ := if e.side j ≠ j then -lam p.q else lam p.q with hcd
  have hwR : 0 < u.re → R = c := by
    intro h0
    have hs : e.side j ≠ j := by
      by_contra hc'
      rw [if_neg (not_not.2 hc')] at hside
      exact absurd h0 (not_lt.2 hside.le)
    rw [hcd, if_pos hs]; exact (wall_vals p hchi (e.side j) j).1 hs
  have hwL : u.re < 0 → L = c := by
    intro h0
    have hs : ¬ e.side j ≠ j := by
      intro hc'
      rw [if_pos hc'] at hside
      exact absurd h0 (not_lt.2 hside.le)
    rw [hcd, if_neg hs]; exact (wall_vals p hchi (e.side j) j).2 hs
  have hc : c = lam p.q ∨ c = -lam p.q := by
    rw [hcd]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [haux, hflow]
  have hidx : (if c = lam p.q then (1:ℤ) else 0) = if e.side j ≠ j then 0 else 1 := by
    have h0 : lam p.q ≠ 0 := IGBlueprint.Lib.N78_1.lam_ne ⟨hp.1.1, hp.1.2⟩
    rw [hcd]
    by_cases hs : e.side j ≠ j
    · rw [if_pos hs, if_pos hs, if_neg fun h => h0 (by linarith)]
    · rw [if_neg hs, if_neg hs, if_pos rfl]
  have hwall := wall_near p.q hp.1 c hc
  rw [hidx] at hwall
  exact (transport_near p.q hp.1 L R c u hu hu1 hfar hwR hwL _ hwall).trans_le
    (measure_mono fun γ hγ => hx e I hg hpl j γ hγ.1 hγ.2)

end IGBlueprint.E3


end
end
