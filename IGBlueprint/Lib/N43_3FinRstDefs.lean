import IGBlueprint.Lib.N43_3FinRstMap
import IGBlueprint.Lib.N43_3FinAsm
import IGBlueprint.Lib.N30_4FinBanCh

/-!
# Node 43.3, the restart: its parts

The field in the slit chart, given the first arc, has the heights of the outgoing word. Parts, each of which stands alone:

* `MeanStep`: the conditional law of the field given the ray, with the boundary values of its mean;
* `ValueStep` (deterministic): in the slit chart this mean is the mean of the outgoing steps;
* `LawStep`: hence the conditional law of the field in the chart, with the measurability of the chart.

`restart_of` puts them together; it uses the steps `VertexStep`, `GapStep`, `SlitStep` and `ChordStep` of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N25_6Fin (Alive)

/-! ### The slit of a ray -/

/-- The conditions of the slit chart for the arc `c`. -/
def Good (l : ArmSlit) (c : Curve) : Prop :=
  Extended l.f half (half \ c.trace) ∧ l.f pole = pole ∧
    (∃ c : ℝ, Tendsto (fun z => localCoord l.f z - z) (cocompact ℂ ⊓ 𝓟 H) (𝓝 (c : ℂ))) ∧
    Lift H (localCoord l.f) l.arg ∧ Tendsto l.arg (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) ∧
    l.opening < 0 ∧ 0 < l.seed ∧ l.seed < l.other ∧
    l.f (realPt l.opening) = pt 0 ∧ l.f (pt 0) = c.finish ∧
    (linePiece 0 l.seed).map l.f = c.rev ∧ (linePiece l.seed l.other).map l.f = c

theorem valid_iff {l : ArmSlit} {a : ArmInput} : l.valid a ↔ Good l a.first := Iff.rfl

/-- The slit chart of a ray from `z`. -/
def slitOf (z : ℂ) (γ : Ray) : ArmSlit := Classical.epsilon fun l => Good l (Ray.limitPath hWin z γ)

theorem slitOf_eq (a : ArmInput) : slitOf a.z (a.incoming .left) = a.slit := rfl

/-- The outgoing word of a ray from `z`. -/
def wordOf (K : ℝ) (w : Word) (z : ℂ) (γ : Ray) : Word := (slitOf z γ).word (inp K w z 0)

theorem wordOf_eq (K : ℝ) (w : Word) (z : ℂ) (h : HField) :
    wordOf K w z ((inp K w z h).incoming .left) = (inp K w z h).slit.word (inp K w z h) := rfl

/-- The ray of the positive colour. -/
def ray (K : ℝ) (w : Word) (z : ℂ) (h : HField) : Ray := halfRay (dual K) (Side.θ .left) (w.unsigned K) z h

/-! ### The arc and the mean -/

/-- The curve `c` is the run of the ray `γ` from `z` to its landing point `x`. -/
structure Run (z : ℂ) (γ : Ray) (c : Curve) (x : ℝ) : Prop where
  fine : N28_2Fin.Fine (around hWin z) γ
  land : Tendsto (fun t => pt (N43_1Fin.pos hWin z γ t)) (late (Alive (around hWin z) γ)) (𝓝 (realPt x))
  walk : ∃ (φ E : ℝ → ℝ) (h : Continuous (whl z (N43_1Fin.pos hWin z γ) (realPt x) φ)),
    Clk (Alive (around hWin z) γ) φ E ∧ c = Curve.ofRaw (whole z (N43_1Fin.pos hWin z γ) (realPt x) φ h) ∧
      Function.Injective (whole z (N43_1Fin.pos hWin z γ) (realPt x) φ h)

/-- The values of the mean `m` of the field given the first arc `c`, a ray with the angle `π / 2`. -/
structure Post (k : ℝ) (b : Steps) (z : ℂ) (γ : Ray) (c : Curve) (m : ℂ → ℝ) : Prop where
  harm : Harmonic (H \ c.finiteTrace) m
  line : ∀ x : ℝ, x ∉ b.changes → (x : ℂ) ∉ c.finiteTrace → Tendsto m (𝓝[H] (x : ℂ)) (𝓝 (b.value x))
  grow : ∀ g r, bankChart (H \ c.finiteTrace) r g → chartBound (m ∘ g) r
  bank : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, N29_7Fin.Fine e ∧ N27_1Fin.Reads hWin z γ e q ∧
    ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) - z ∈ e.trace q) →
      MapsTo f (halfDisk R) (H \ c.finiteTrace) → ∀ y ∈ Ioo (-R) R,
        Tendsto (fun w => m (f w) - (e.extMean (.flow k 0 0) q (f w - z) - π / 2 * chi k)) (𝓝[H] (y : ℂ)) (𝓝 0)

/-- **The conditional law of the field given the ray** is the free field off the arc, with a mean as in `Post`. -/
def MeanStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H →
    let P := (w.unsigned K).law
    let c := fun h => Ray.limitPath hWin z (ray K w z h)
    ∃ M : HField → HField, GreenGiven P (readSigma P (ray K w z)) id M (fun h => H \ (c h).finiteTrace) ∧
      (∀ᵐ h ∂P, HarmonicDist (M h) (H \ (c h).finiteTrace)) ∧
      ∀ᵐ h ∂P, Post (dual K) (w.unsigned K) z (ray K w z h) (c h) (hvalue (M h))

/-- The mean `m` in the slit chart. -/
def pulled (l : ArmSlit) (k : ℝ) (m : ℂ → ℝ) (v : ℂ) : ℝ :=
  m (localCoord l.f (localCoord l.invM v)) + π / 2 * chi k - chi k * l.arg (localCoord l.invM v) +
    2 * chi k * ((l.q : ℂ) - v).arg

/-- **The values in the slit chart** (deterministic): the mean in the chart is the mean of the outgoing steps. -/
def ValueStep : Prop :=
  ∀ (a : ArmInput) (l : ArmSlit) (m : ℂ → ℝ), 8 ≤ a.K → a.w.twoEnded a.K → Arc a → a.w.cum .right a.x < 0 →
    l.valid a → (l.steps a).valid →
    (Passage.ray hWin a.z (a.incoming .left) a.k (Side.θ .left)).wallGap a.k a.x (a.b.value a.x) .right (a.contactGap .left) →
    Run a.z (a.incoming .left) a.first a.x → Post a.k a.b a.z (a.incoming .left) a.first m →
    ∀ v ∈ H, pulled l a.k m v = (l.steps a).mean v

/-- **The field in the slit chart**: from the conditional law off the arc to the conditional law in the chart. -/
def LawStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ) (M : HField → HField), 8 ≤ K → w.twoEnded K → z ∈ H →
    let P := (w.unsigned K).law
    let R := ray K w z
    let c := fun h => Ray.limitPath hWin z (R h)
    GreenGiven P (readSigma P R) id M (fun h => H \ (c h).finiteTrace) →
    (∀ᵐ h ∂P, HarmonicDist (M h) (H \ (c h).finiteTrace)) →
    (∀ᵐ h ∂P, Run z (R h) (c h) (inp K w z h).x) →
    (∀ᵐ h ∂P, Wrong (inp K w z h) → Arc (inp K w z h) ∧ Good (slitOf z (R h)) (c h) ∧
      ((slitOf z (R h)).steps (inp K w z h)).valid ∧
      ∀ v ∈ H, pulled (slitOf z (R h)) (dual K) (hvalue (M h)) v = ((slitOf z (R h)).steps (inp K w z h)).mean v) →
    Given (P.restrict {h | Wrong (inp K w z h)}) R (fun h => (slitOf z (R h)).actual (inp K w z h))
      (fun γ => (wordOf K w z γ).field (dual K))

/-! ### The run -/

/-- **The first arc is the run of its ray.** -/
theorem ae_run {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hk' : k ≤ 8 / 3) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∀ x : ℝ, (halfPath k θ b z h).finish = realPt x → Run z (halfRay k θ b z h) (halfPath k θ b z h) x := by
  filter_upwards [ae_level_simple (θ := θ) hk hk' hb hz, ae_fine_half (θ := θ) hk hb hz,
    landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h h1 hf ⟨q, hq, hl⟩
  have hP := path_of_fine hf
  have hw := hf.walks
  obtain ⟨i1, i2⟩ := ray_inj hf h1
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have hhalf : ∀ t ∈ Lv k θ b z h, pt (Xr k θ b z h t) ∈ half := fun t ht => ⟨_, hP.maps ht, rfl⟩
  have hfr : ∀ y ∈ half, y ≠ q := fun y hy he => by
    rw [N17_2Far.isOpen_half.frontier_eq] at hq
    exact hq.2 (he ▸ hy)
  have he : halfPath k θ b z h = Curve.ofRaw (whole z (Xr k θ b z h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c)
      ⟨_, hlim⟩) hlim
  have hinj : Function.Injective (whole z (Xr k θ b z h) q φ hcont) := by
    have key : ∀ u v : unitInterval, u < v → whl z (Xr k θ b z h) q φ u ≠ whl z (Xr k θ b z h) q φ v := fun u v huv he => by
      have huv' : (u : ℝ) < v := huv
      have hv0 : (0 : ℝ) < v := u.2.1.trans_lt huv'
      have hu1 : (u : ℝ) < 1 := huv'.trans_le v.2.2
      rcases u.2.1.eq_or_lt with h0 | h0
      · rw [← h0, whl_zero] at he
        rcases v.2.2.eq_or_lt with h3 | h3
        · rw [h3, whl_one] at he; exact hfr _ ⟨z, hz, rfl⟩ he
        · rw [whl_mid ⟨hv0, h3⟩] at he
          exact i2 _ (hc.maps ⟨hv0, h3⟩) (OnePoint.coe_injective he).symm
      · rw [whl_mid ⟨h0, hu1⟩] at he
        rcases v.2.2.eq_or_lt with h3 | h3
        · rw [h3, whl_one] at he; exact hfr _ (hhalf _ (hc.maps ⟨h0, hu1⟩)) he
        · rw [whl_mid ⟨hv0, h3⟩] at he
          have h4 := i1 (hc.maps ⟨h0, hu1⟩) (hc.maps ⟨hv0, h3⟩) (OnePoint.coe_injective he)
          exact huv'.ne (hc.mono.injOn ⟨h0, hu1⟩ ⟨hv0, h3⟩ h4)
    intro u v he
    rcases lt_trichotomy u v with h3 | h3 | h3
    · exact absurd he (key u v h3)
    · exact h3
    · exact absurd he.symm (key v u h3)
  intro x hx
  have hqx : q = realPt x := by
    rw [← hx, he, N4_3Rep.finish_ofRaw]
    show _ = whl z (Xr k θ b z h) q φ 1
    rw [whl_one]
  subst hqx
  exact ⟨hf, lands_iff.1 hl, φ, E, hcont, hc, he, hinj⟩

theorem Run.start {z : ℂ} {γ : Ray} {c : Curve} {x : ℝ} (h : Run z γ c x) : c.start = pt z := by
  obtain ⟨φ, E, hw, -, h2, -⟩ := h.walk
  rw [h2, N4_3Rep.start_ofRaw]
  show whl z _ _ φ 0 = _
  rw [whl_zero]

/-- **A first arc on the wrong shore** satisfies the conditions of the slit chart. -/
theorem ae_arc (hV : VertexStep) {K : ℝ} {w : Word} {z : ℂ} (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, Run z (ray K w z h) (inp K w z h).first (inp K w z h).x ∧
      (Wrong (inp K w z h) → Arc (inp K w z h)) := by
  have hk := dual_flowing hK
  filter_upwards [hV K w z hK hw hz .left, innerStep _ (Side.θ .left) _ z hk.1.1 hk.2 (steps_valid K w) hz,
    ae_whole (θ := Side.θ .left) hk.1 (by linarith [hk.2]) (steps_valid K w) hz,
    ae_run (θ := Side.θ .left) hk.1 (by linarith [hk.2]) (steps_valid K w) hz] with h h1 h2 ⟨g, hg⟩ h3
  have h1' : (inp K w z h).first.finish ∉ insert pole (realPt '' (w.breaks : Set ℝ)) := h1
  have hfin : (inp K w z h).first.finish ∈ frontier half := by
    have h4 : (inp K w z h).first = Curve.ofRaw g := hg.eq
    rw [h4, N4_3Rep.finish_ofRaw]; exact hg.one
  rcases real_or_pole hfin with h4 | ⟨y, hy⟩
  · exact absurd (Or.inl h4) h1'
  have hx : (inp K w z h).x = y := by
    show (value (inp K w z h).first.finish).re = y
    rw [hy]; rfl
  have hr : Run z (ray K w z h) (inp K w z h).first (inp K w z h).x := h3 _ (by rw [hx]; exact hy)
  refine ⟨hr, fun hwr => ⟨hz, hr.start, by rw [hx]; exact hy, h2.1, h2.2, hwr.1, fun hb => h1' (Or.inr ⟨y, ?_, hy.symm⟩)⟩⟩
  rw [← hx]; exact hb

/-- **The restart from its parts.** -/
theorem restart_of (hV : VertexStep) (hG : GapStep) (hS : SlitStep) (hC : ChordStep) (hM : MeanStep) (hD : ValueStep)
    (hL : LawStep) : RestartStep := by
  intro K w z hK hw hz k R P
  refine ⟨wordOf K w z, slitOf z, ?_, ae_of_all _ fun h => ⟨rfl, rfl⟩⟩
  obtain ⟨M, h1, h2, h3⟩ := hM K w z hK hw hz
  refine hL K w z M hK hw hz h1 h2 ?_ ?_
  · filter_upwards [ae_arc hV hK hw hz] with h h4 using h4.1
  · filter_upwards [ae_arc hV hK hw hz, h3, hG K w z hK hw hz .left] with h ⟨h4, h5⟩ h6 h7 hwr
    have hA := h5 hwr
    have hl : (slitOf z (ray K w z h)).valid (inp K w z h) := Classical.epsilon_spec (hS _ hA)
    have hs := (hC _ _ ∅ hK hw hA hl hwr.2).1
    have hg := (h7 _ (by exact_mod_cast hA.off) hA.finish).1
    rw [show Side.left.opp.sign = 1 from rfl, one_mul] at hg
    exact ⟨hA, hl, hs, hD _ _ _ hK hw hA hwr.2 hl hs hg h4 h6⟩

end IGBlueprint.Lib.N43_3Fin.Rst
