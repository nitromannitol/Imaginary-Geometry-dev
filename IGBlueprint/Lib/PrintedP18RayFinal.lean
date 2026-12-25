import IGBlueprint.Lib.PrintedP4PathSame
import IGBlueprint.Lib.PrintedP18RayUnique
import IGBlueprint.Lib.PrintedP18LineFollow
import IGBlueprint.Lib.PrintedP4RayTipGerm

/-!
# IG IV, Theorem 1.8, last sentence for a line from inside, among rays which do not return

`RayUniqueAway` from two facts about the line `B` and a second flow line `C` from its tip: they share a
germ at the tip (`RayGerm`), and helpers follow them at every common pair of times (`RayFollow`). The rays
are cut at a live time to continuous paths which rest nowhere, and `path_same` compares these.
The helpers follow by `ray_follow`, the germ is `ray_tip_germ`; together they give `RayLastAway`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- `C` runs like `B` from `s`, up to times as close to `s` as wanted. -/
def TipShared (B C : Passage) (s : ℝ) : Prop :=
  ∀ b, s < b → ∃ g ∈ Ioo s b, ∃ g' ∈ Ioo s b, C.piece s g = B.piece s g'

/-- Helpers follow `B` and `C` at every common pair of times after `s`, before `t₁` and `t`. -/
def PairsFollow (B C : Passage) (s t t₁ : ℝ) : Prop :=
  ∀ β γ : ℝ → ℂ, Continuous β → Continuous γ → EqOn β B.pos (Iic t₁) → EqOn γ C.pos (Iic t) →
    ∀ u v, s < u → u < t₁ → s < v → v < t → HelperFollow β γ t t₁ u v

/-- A path continuous on every interval which ends at `m`, stopped at `m`, is continuous. -/
theorem continuous_frozen {f : ℝ → ℂ} {m : ℝ} (h : ∀ a, ContinuousOn f (Icc a m)) :
    Continuous fun y => f (min m y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h1 : ContinuousOn (fun y => f (min m y)) (Ioi (min m y₀ - 1)) :=
    (h (min m y₀ - 1)).comp (continuous_const.min continuous_id).continuousOn fun y hy =>
      ⟨le_min (by linarith [min_le_left m y₀]) (le_of_lt hy), min_le_left _ _⟩
  exact h1.continuousAt (Ioi_mem_nhds (by linarith [min_le_right m y₀]))

theorem passage_piece_congr {a b : Passage} {s u : ℝ} (su : s ≤ u)
    (h : EqOn a.pos b.pos (Icc s u)) : a.piece s u = b.piece s u := by
  refine IGBlueprint.Lib.N1_2.ofFun_congr fun y hy => congrArg pt (h ?_)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 su) hy.1), ?_⟩
  have := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 su)
  linarith

/-- The position of a regular ray at a live time at which its trace is away from its start. -/
theorem rayPos_eq {k θ : ℝ} {z : ℂ} {γ : Ray} {v : ℝ} (hr : Rg (.flow k 0 0) (around hWin z) γ)
    (hv : Ray.live (around hWin z) γ v) (hne : (Ray.atClock (around hWin z) γ v).η v ≠ 0) :
    (Passage.ray hWin z γ k θ).pos v = (Ray.atClock (around hWin z) γ v).η v + z := by
  have hw := IGBlueprint.Lib.N28_2Fin.walks_of_rg hr
  have h1 := hw.exp_logPath (t := v) hv hne
  have h0 : (Passage.ray hWin z γ k θ).pos v
      = Complex.exp (deck 0 (Ray.logPath (around hWin z) γ v)) + z := rfl
  have h2 : ∀ x : ℂ, deck 0 x = x := fun x => by simp [deck]
  rw [h0, h2, h1]
  rfl

/-- Before a live time `m` the trace of a regular ray is read on one level. -/
theorem trace_level {c : Seed} {V : Window} {γ : Ray} (hr : Rg c V γ) {v m : ℝ} (h : v ≤ m)
    (lm : Ray.live V γ m) :
    (Ray.atClock V γ v).η v = (γ (sInf {n | m ≤ Ray.endTime V γ n})).η v := by
  rw [← IGBlueprint.Lib.N30_4Fin.past_eq hr h lm]
  change (γ (sInf {n | m ≤ Ray.endTime V γ n})).η (min m v) = _
  rw [min_eq_right h]

/-- Stopped at a live time before which its trace is away from its start, a regular ray is a
continuous path which rests nowhere. -/
theorem ray_path {k θ : ℝ} {z : ℂ} {γ : Ray} {m : ℝ} (hr : Rg (.flow k 0 0) (around hWin z) γ)
    (lm : Ray.live (around hWin z) γ m)
    (ne : ∀ v ≤ m, (Ray.atClock (around hWin z) γ v).η v ≠ 0) (s : ℝ) :
    Continuous (fun y => (Passage.ray hWin z γ k θ).pos (min m y)) ∧
      Moves (fun y => (Passage.ray hWin z γ k θ).pos (min m y)) s m := by
  have live : ∀ v ≤ m, Ray.live (around hWin z) γ v := fun v hv => lm.imp fun _ h => hv.trans h
  refine ⟨continuous_frozen fun a => continuousOn_rayPos hr (fun v hv => live v hv.2)
    (fun v hv => ne v hv.2), fun a b _ hab hb hc => ?_⟩
  have eb : m ≤ Ray.endTime (around hWin z) γ
      (sInf {n | m ≤ Ray.endTime (around hWin z) γ n}) := Rg.clock_le lm
  have val : ∀ y ≤ m, (Passage.ray hWin z γ k θ).pos (min m y)
      = (γ (sInf {n | m ≤ Ray.endTime (around hWin z) γ n})).η y + z := by
    intro y hy
    rw [min_eq_right hy, rayPos_eq hr (live y hy) (ne y hy), trace_level hr hy lm]
  refine IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to ((hr.adm _).geometricTo_le eb) hab hb
    fun y hy => ?_
  have h : (Passage.ray hWin z γ k θ).pos (min m y) = (Passage.ray hWin z γ k θ).pos (min m a) := hc y hy
  rw [val y (hy.2.trans hb), val a (hab.le.trans hb)] at h
  exact add_right_cancel h

/-- **The two rays are the same curve**, when the second one does not return to its start. -/
theorem ray_same {k θ : ℝ} {z : ℂ} {γ Y : Ray} {s t t₁ : ℝ}
    (hr : Rg (.flow k 0 0) (around hWin z) γ) (hF : N28_2Fin.Fine (around hWin z) γ)
    (hY : Rg (.flow k 0 0) (around hWin z) Y) (st : s < t) (st₁ : s < t₁)
    (lY : Ray.live (around hWin z) Y t) (lB : Ray.live (around hWin z) γ t₁)
    (away : ∀ v, Ray.live (around hWin z) Y v → (Ray.atClock (around hWin z) Y v).η v ≠ 0)
    (germ : TipShared (Passage.ray hWin z γ k θ) (Passage.ray hWin z Y k θ) s)
    (follow : PairsFollow (Passage.ray hWin z γ k θ) (Passage.ray hWin z Y k θ) s t t₁) :
    SameUpTo (fun u => (Passage.ray hWin z γ k θ).piece s u)
      (fun u => (Passage.ray hWin z Y k θ).piece s u) s t₁ t := by
  have neB : ∀ v ≤ t₁, (Ray.atClock (around hWin z) γ v).η v ≠ 0 := fun v hv =>
    trace_ne hF (lB.imp fun _ h => hv.trans h)
  have neY : ∀ v ≤ t, (Ray.atClock (around hWin z) Y v).η v ≠ 0 := fun v hv =>
    away v (lY.imp fun _ h => hv.trans h)
  obtain ⟨cβ, mβ⟩ := ray_path (θ := θ) hr lB neB s
  obtain ⟨cγ, mγ⟩ := ray_path (θ := θ) hY lY neY s
  set B := Passage.ray hWin z γ k θ
  set C := Passage.ray hWin z Y k θ
  set β : ℝ → ℂ := fun y => B.pos (min t₁ y) with hβ
  set δ : ℝ → ℂ := fun y => C.pos (min t y) with hδ
  have eβ : EqOn β B.pos (Iic t₁) := fun y hy => by
    rw [hβ]; exact congrArg B.pos (min_eq_right hy)
  have eδ : EqOn δ C.pos (Iic t) := fun y hy => by
    rw [hδ]; exact congrArg C.pos (min_eq_right hy)
  have pβ : ∀ u, s ≤ u → u ≤ t₁ → (bare β).piece s u = B.piece s u := fun u h1 h2 =>
    passage_piece_congr h1 fun y hy => eβ (hy.2.trans h2)
  have pδ : ∀ u, s ≤ u → u ≤ t → (bare δ).piece s u = C.piece s u := fun u h1 h2 =>
    passage_piece_congr h1 fun y hy => eδ (hy.2.trans h2)
  obtain ⟨g, hg, g', hg', e⟩ := germ (min t t₁) (lt_min st st₁)
  have gt : g ≤ t := (hg.2.trans_le (min_le_left _ _)).le
  have gt' : g' ≤ t₁ := (hg'.2.trans_le (min_le_right _ _)).le
  have germ' : ∃ g g' : ℝ, s < g ∧ s < g' ∧ Moves β s (max t₁ g') ∧ Moves δ s (max t g) ∧
      (bare δ).piece s g = (bare β).piece s g' := by
    refine ⟨g, g', hg.1, hg'.1, ?_, ?_, ?_⟩
    · rwa [max_eq_left gt']
    · rwa [max_eq_left gt]
    · rw [pδ g hg.1.le gt, pβ g' hg'.1.le gt']
      exact e
  rcases path_same cβ cγ st st₁ germ'
      (fun u v _ h1 h2 h3 h4 _ => follow β δ cβ cγ eβ eδ u v h1 h2 h3 h4)
    with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
  · refine Or.inl ⟨u, hu, ?_⟩
    show B.piece s u = C.piece s t
    rw [← pβ u hu.1.le hu.2, h, pδ t st.le le_rfl]
  · refine Or.inr ⟨u, hu, ?_⟩
    show C.piece s u = B.piece s t₁
    rw [← pδ u hu.1.le hu.2, h, pβ t₁ st₁.le le_rfl]

/-- A property at every tip at which `RayLast` speaks, with the set which is kept off. -/
def Lines.atTips (S : Lines p q N Ω) (ω : Ω) (Q : Fin q → Set ℂ → ℝ → Prop) : Prop :=
  ∀ i : Fin q,
    (∀ s, S.rayStop i ω s → s ∈ (S.ray i ω).I → (S.ray i ω).pos s ∉ S.others (.inr i) ω →
      Q i (S.others (.inr i) ω) s) ∧
    ((∀ j, S.ξ j = .inr i → S.ρ j ω = ⊥) →
      ∀ s : ℚ, (∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) →
        Q i (S.all ω) s)

/-- The line and every second flow line from its tip share a germ. -/
def RayGerm (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ᵐ ω ∂P, S.atTips ω fun i T s => ∀ (Y : Ray) (t t₁ : ℝ), S.rayFromAway i T ω s Y t → s < t₁ →
    (∀ v ∈ Icc s t₁, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ T) →
    TipShared (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s

/-- Helpers follow the line and every second flow line from its tip which does not return. -/
def RayFollow (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ᵐ ω ∂P, S.atTips ω fun i T s => ∀ (Y : Ray) (t t₁ : ℝ), S.rayFromAway i T ω s Y t → s < t₁ →
    (∀ v ∈ Icc s t₁, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ T) →
    PairsFollow (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s t t₁

/-- **Uniqueness from the germ and the helpers**, among the rays which do not return to their start. -/
theorem rayUniqueAway_of_germ_follow (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) (hg : RayGerm P S) (hf : RayFollow P S) :
    RayUniqueAway P S := by
  have hk : flowing S.k := hS.1
  have hb : S.b.valid := hS.2.1
  have hγ : ∀ i, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.z i) (S.θ i) S.h (S.γ i) :=
    hS.2.2.2.2.2.1
  have hreg : ∀ᵐ ω ∂P, ∀ i, Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k hk) (N43_1Fin.half_fits hb) (hγ i)
  have hfine : ∀ᵐ ω ∂P, ∀ i, N28_2Fin.Fine (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i)
  filter_upwards [hreg, hfine, hg, hf] with ω h3 h4 h5 h6 i
  refine ⟨fun s h1 h2 h7 Y t t₁ hY st₁ free => ?_, fun hn s hs Y t t₁ hY st₁ free => ?_⟩
  · exact ray_same (h3 i) (h4 i) hY.regular hY.lt st₁
      (hY.free t ⟨hY.lt.le, le_rfl⟩).1 (free t₁ ⟨st₁.le, le_rfl⟩).1 hY.away
      ((h5 i).1 s h1 h2 h7 Y t t₁ hY st₁ free) ((h6 i).1 s h1 h2 h7 Y t t₁ hY st₁ free)
  · exact ray_same (h3 i) (h4 i) hY.regular hY.lt st₁
      (hY.free t ⟨hY.lt.le, le_rfl⟩).1 (free t₁ ⟨st₁.le, le_rfl⟩).1 hY.away
      ((h5 i).2 hn s hs Y t t₁ hY st₁ free) ((h6 i).2 hn s hs Y t t₁ hY st₁ free)

/-- **`RayLastAway` up to the germ and the helpers.** -/
theorem rayLastAway_of_germ_follow (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) (hg : RayGerm P S) (hf : RayFollow P S) :
    RayLastAway P S :=
  rayLastAway_of_unique P S hS (rayUniqueAway_of_germ_follow P S hS hg hf)


/-- **The helpers follow both rays**, almost surely. -/
theorem ae_rayFollow (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) : RayFollow P S := by
  have hk : flowing S.k := hS.1
  have hb : S.b.valid := hS.2.1
  have hγ : ∀ i, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.z i) (S.θ i) S.h (S.γ i) :=
    hS.2.2.2.2.2.1
  have hreg : ∀ᵐ ω ∂P, ∀ i, Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k hk) (N43_1Fin.half_fits hb) (hγ i)
  have hfine : ∀ᵐ ω ∂P, ∀ i, N28_2Fin.Fine (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i)
  have hf := ae_all_iff.2 fun i : Fin q => ray_follow P S hS (.inr i)
  filter_upwards [hreg, hfine, hf, ae_fromTip_stop P S hS, ae_fromTip_start P S hS]
    with ω h1 h2 h3 h4 h5 i
  -- one pair of rays, the line followed by helpers up to `t₁`
  have both : ∀ (T : Set ℂ) (s : ℝ) (Y : Ray) (t t₁ : ℝ), S.rayFromAway i T ω s Y t →
      S.rayFrom i T ω s (S.γ i ω) t₁ →
      PairsFollow (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s t t₁ := by
    intro T s Y t t₁ hY line β γ cβ cγ eβ eγ u v su ut sv vt
    refine h3 i (S.z i) (S.z i) (S.γ i ω) Y S.k S.k (S.θ i) (S.θ i) (S.rest ω) T β γ s t t₁
      (h1 i) hY.regular (fun y hy _ => ?_) (fun y hy _ => ?_) cβ cγ eβ eγ u v
      (line.goes u su ut) (hY.goes v sv vt) ut vt
    · exact trace_ne (h2 i) hy
    · exact hY.away y hy
  refine ⟨fun s hst hsI hsT Y t t₁ hY st₁ free => ?_, fun hn s hs Y t t₁ hY st₁ free => ?_⟩
  · exact both _ _ Y t t₁ hY (h4 i s hst hsI hsT t₁ st₁ free)
  · exact both _ _ Y t t₁ hY (h5 i hn s hs t₁ st₁ free)

/-- **`RayLastAway` up to the germ.** -/
theorem rayLastAway_of_germ (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) (hg : RayGerm P S) : RayLastAway P S :=
  rayLastAway_of_germ_follow P S hS hg (ae_rayFollow P S hS)

/-- **The line and every second flow line from its tip share a germ**, almost surely. -/
theorem ae_rayGerm (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) : RayGerm P S := by
  have hk : flowing S.k := hS.1
  have hb : S.b.valid := hS.2.1
  have hγ : ∀ i, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.z i) (S.θ i) S.h (S.γ i) :=
    hS.2.2.2.2.2.1
  have hreg : ∀ᵐ ω ∂P, ∀ i, Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k hk) (N43_1Fin.half_fits hb) (hγ i)
  have hfine : ∀ᵐ ω ∂P, ∀ i, N28_2Fin.Fine (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i)
  filter_upwards [hreg, hfine, ae_fromTip_stop P S hS, ae_fromTip_start P S hS]
    with ω h1 h2 h4 h5 i
  have both : ∀ (T : Set ℂ) (s : ℝ) (Y : Ray) (t t₁ : ℝ), S.rayFromAway i T ω s Y t → s < t₁ →
      S.rayFrom i T ω s (S.γ i ω) t₁ →
      TipShared (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s := by
    intro T s Y t t₁ hY st₁ line b sb
    have lB : Ray.live (around hWin (S.z i)) (S.γ i ω) t₁ := (line.free t₁ ⟨st₁.le, le_rfl⟩).1
    have lY : Ray.live (around hWin (S.z i)) Y t := (hY.free t ⟨hY.lt.le, le_rfl⟩).1
    have neB : ∀ v ≤ t₁, (Ray.atClock (around hWin (S.z i)) (S.γ i ω) v).η v ≠ 0 := fun v hv =>
      trace_ne (h2 i) (lB.imp fun _ h => hv.trans h)
    have neY : ∀ v ≤ t, (Ray.atClock (around hWin (S.z i)) Y v).η v ≠ 0 := fun v hv =>
      hY.away v (lY.imp fun _ h => hv.trans h)
    have mB : Moves (S.ray i ω).pos s t₁ := by
      intro x y hx hxy hy hc
      refine (ray_path (θ := S.θ i) (h1 i) lB neB s).2 x y hx hxy hy fun w hw => ?_
      show (Passage.ray hWin (S.z i) (S.γ i ω) S.k (S.θ i)).pos (min t₁ w)
        = (Passage.ray hWin (S.z i) (S.γ i ω) S.k (S.θ i)).pos (min t₁ x)
      rw [min_eq_right (hw.2.trans hy), min_eq_right (hxy.le.trans hy)]
      exact hc w hw
    have mC : Moves (Passage.ray hWin (S.z i) Y S.k (S.θ i)).pos s t := by
      intro x y hx hxy hy hc
      refine (ray_path (θ := S.θ i) hY.regular lY neY s).2 x y hx hxy hy fun w hw => ?_
      show (Passage.ray hWin (S.z i) Y S.k (S.θ i)).pos (min t w)
        = (Passage.ray hWin (S.z i) Y S.k (S.θ i)).pos (min t x)
      rw [min_eq_right (hw.2.trans hy), min_eq_right (hxy.le.trans hy)]
      exact hc w hw
    obtain ⟨u, v, su, ub, sv, vb, e⟩ := ray_tip_germ (h2 i) (h1 i) hY.regular hY.past line.start
      hY.start st₁ mB hY.lt mC b sb
    exact ⟨u, ⟨su, ub⟩, v, ⟨sv, vb⟩, e⟩
  refine ⟨fun s hst hsI hsT Y t t₁ hY st₁ free => ?_, fun hn s hs Y t t₁ hY st₁ free => ?_⟩
  · exact both _ _ Y t t₁ hY st₁ (h4 i s hst hsI hsT t₁ st₁ free)
  · exact both _ _ Y t t₁ hY st₁ (h5 i hn s hs t₁ st₁ free)

/-- **Theorem 1.8, last sentence, for a line from inside**, among the rays which do not return to
their starting point. -/
theorem rayLastAway (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) : RayLastAway P S :=
  rayLastAway_of_germ P S hS (ae_rayGerm P S hS)

end IGBlueprint.PrintedIV.P18
