import IGBlueprint.Lib.PrintedP18Double
import IGBlueprint.Lib.PrintedP18Links
import IGBlueprint.Lib.PrintedP18RayFinal
import IGBlueprint.Lib.PrintedP18LineFollow
import IGBlueprint.Lib.PrintedP18Whole
import IGBlueprint.Lib.PrintedP4RayContact

/-!
# IG IV, Theorem 1.8, last sentence, at a tip on another line: no second flow line, upper half plane

A curve `Y` from the tip which is linked to the line near the tip (`SharesHelper`) and is run by
helper lines at every time (`touch`) is the line, up to the first contact of either.

* `touch_same`: the common helper of the two curves, cut to its live times, links them near the tip
  in the sense of `Linked`, and helpers follow each pair of the three (`Sound.follow`). So the two
  have a common start (`common_start_of_linked`), and `ray_same` compares them.
* `rayDoubleOnly_of_touch`: `RayDoubleOnly`, if the line itself is run by helpers at every time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin

/-- The helpers run a passage from an earlier time on too, and off no set at all. -/
theorem goes_weaken {A : ℕ → Passage} {Z T : Set ℂ} {B : Passage} {s s' v : ℝ}
    (h : Goes A Z B T s v) (hs : s' ≤ s) : Goes A univ B ∅ s' v := by
  obtain ⟨n, a, c, h1, h2, h3, h4, -, h6⟩ := h
  exact ⟨n, a, c, hs.trans_lt h1, h2, h3, h4, fun _ _ => notMem_empty _,
    joinedBy_mono (subset_univ _) h6⟩

/-- A helper runs itself. -/
theorem goes_self {A : ℕ → Passage} (n : ℕ) {m M u : ℝ} (hI : Icc m M ⊆ (A n).I) (h1 : m < u)
    (h2 : u < M) : Goes A univ (A n) ∅ m u := by
  have h0 : Icc ((m + u) / 2) M ⊆ (A n).I := (Icc_subset_Icc_left (by linarith)).trans hI
  exact ⟨n, (m + u) / 2, M, by linarith, by linarith, h2, h0, fun _ _ => notMem_empty _,
    (m + u) / 2, M, by linarith, h0, fun _ _ _ => mem_univ _, rfl⟩

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The facts about the lines and helpers which hold almost surely. -/
structure Sound (S : Lines p q N Ω) (ω : Ω) : Prop where
  reg : ∀ i, Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω)
  fine : ∀ i, N28_2Fin.Fine (around hWin (S.z i)) (S.γ i ω)
  regA : ∀ (i : Fin q) n, Rg (.flow S.k 0 0) (around hWin (S.zs n)) (S.C (.inr i) n ω)
  fineA : ∀ (i : Fin q) n, N28_2Fin.Fine (around hWin (S.zs n)) (S.C (.inr i) n ω)
  /-- Two rays which are run by the helpers are followed by them at every pair of times. -/
  follow : ∀ (i : Fin q) (z z' : ℂ) (Y Y' : Ray) (β γ : ℝ → ℂ) (s t t₁ : ℝ),
    Rg (.flow S.k 0 0) (around hWin z) Y → Rg (.flow S.k 0 0) (around hWin z') Y' →
    (∀ v, Ray.live (around hWin z) Y v → (Ray.atClock (around hWin z) Y v).η v ≠ 0) →
    (∀ v, Ray.live (around hWin z') Y' v → (Ray.atClock (around hWin z') Y' v).η v ≠ 0) →
    Continuous β → Continuous γ → EqOn β (Passage.ray hWin z Y S.k (S.θ i)).pos (Iic t₁) →
    EqOn γ (Passage.ray hWin z' Y' S.k (S.θ i)).pos (Iic t) →
    ∀ u v, Goes (S.helper (.inr i) ω) univ (Passage.ray hWin z Y S.k (S.θ i)) ∅ s u →
      Goes (S.helper (.inr i) ω) univ (Passage.ray hWin z' Y' S.k (S.θ i)) ∅ s v →
      u < t₁ → v < t → HelperFollow β γ t t₁ u v

theorem ae_sound {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P) : ∀ᵐ ω ∂P, Sound S ω := by
  obtain ⟨hk, hb, -, -, -, hγ, -, -, -, -, -, -, -, -, hC⟩ := id hS
  have h1 : ∀ᵐ ω ∂P, ∀ i, Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k hk) (N43_1Fin.half_fits hb) (hγ i)
  have h2 : ∀ᵐ ω ∂P, ∀ i, N28_2Fin.Fine (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i)
  have h3 : ∀ᵐ ω ∂P, ∀ (i : Fin q) n,
      Rg (.flow S.k 0 0) (around hWin (S.zs n)) (S.C (.inr i) n ω) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun n =>
      N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k hk) (N43_1Fin.half_fits hb) (hC (.inr i) n)
  have h4 : ∀ᵐ ω ∂P, ∀ (i : Fin q) n,
      N28_2Fin.Fine (around hWin (S.zs n)) (S.C (.inr i) n ω) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_ray_fine hk hb (hC (.inr i) n)
  have h5 := ae_all_iff.2 fun i : Fin q => ray_follow P S hS (.inr i)
  filter_upwards [h1, h2, h3, h4, h5] with ω h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, h4, fun i z z' Y Y' β γ s t t₁ hY hY' ne ne' cβ cγ eβ eγ u v g g'
    ut vt => ?_⟩
  exact h5 i z z' Y Y' S.k S.k (S.θ i) (S.θ i) univ ∅ β γ s t t₁ hY hY'
    (fun y hy _ => ne y hy) (fun y hy _ => ne' y hy) cβ cγ eβ eγ u v g g' ut vt

/-- A regular ray away from its start, stopped at a live time `m`: the path and its pieces. -/
theorem ray_stopped {k θ : ℝ} {z : ℂ} {γ : Ray} {m : ℝ} (hr : Rg (.flow k 0 0) (around hWin z) γ)
    (lm : Ray.live (around hWin z) γ m)
    (ne : ∀ v, Ray.live (around hWin z) γ v → (Ray.atClock (around hWin z) γ v).η v ≠ 0) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∀ s, Moves f s m) ∧
      EqOn f (Passage.ray hWin z γ k θ).pos (Iic m) ∧
      ∀ a c, a ≤ c → c ≤ m → (bare f).piece a c = (Passage.ray hWin z γ k θ).piece a c := by
  have ne' : ∀ v ≤ m, (Ray.atClock (around hWin z) γ v).η v ≠ 0 := fun v hv =>
    ne v (lm.imp fun _ h => hv.trans h)
  have e : EqOn (fun y => (Passage.ray hWin z γ k θ).pos (min m y))
      (Passage.ray hWin z γ k θ).pos (Iic m) := fun y hy =>
    congrArg (Passage.ray hWin z γ k θ).pos (min_eq_right hy)
  exact ⟨_, (ray_path hr lm ne' 0).1, fun s => (ray_path hr lm ne' s).2, e,
    fun a c h1 h2 => passage_piece_congr h1 fun y hy => e (hy.2.trans h2)⟩

omit [MeasurableSpace Ω] in
/-- **No second flow line from the tip**: a curve which is linked to the line near the tip and run
by helpers at every time is the line, up to the end of either. -/
theorem touch_same (S : Lines p q N Ω) {ω : Ω} (hω : Sound S ω) {i : Fin q} {Y : Ray} {s t t₁ : ℝ}
    {T T' : Set ℂ} (hY : Rg (.flow S.k 0 0) (around hWin (S.z i)) Y) (st : s < t) (st₁ : s < t₁)
    (lY : Ray.live (around hWin (S.z i)) Y t) (lB : Ray.live (around hWin (S.z i)) (S.γ i ω) t₁)
    (away : ∀ v, Ray.live (around hWin (S.z i)) Y v →
      (Ray.atClock (around hWin (S.z i)) Y v).η v ≠ 0)
    (past : Ray.atClock (around hWin (S.z i)) Y s = Ray.atClock (around hWin (S.z i)) (S.γ i ω) s)
    (heights : S.SharesHelper i ω s Y)
    (touchY : ∀ v, s < v → v < t → Goes (S.helper (.inr i) ω) (S.rest ω)
      (Passage.ray hWin (S.z i) Y S.k (S.θ i)) T s v)
    (touchB : ∀ v, s < v → v < t₁ → Goes (S.helper (.inr i) ω) (S.rest ω) (S.ray i ω) T' s v) :
    SameUpTo (fun u => (S.ray i ω).piece s u)
      (fun u => (Passage.ray hWin (S.z i) Y S.k (S.θ i)).piece s u) s t₁ t := by
  have neB : ∀ v, Ray.live (around hWin (S.z i)) (S.γ i ω) v →
      (Ray.atClock (around hWin (S.z i)) (S.γ i ω) v).η v ≠ 0 := fun v hv => trace_ne (hω.fine i) hv
  have pairs : PairsFollow (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s t t₁ :=
    fun β γ cβ cγ eβ eγ u v su ut sv vt =>
      hω.follow i _ _ _ _ β γ s t t₁ (hω.reg i) hY neB away cβ cγ eβ eγ u v
        (goes_weaken (touchB u su ut) le_rfl) (goes_weaken (touchY v sv vt) le_rfl) ut vt
  obtain ⟨β, cβ, mβ, eβ, pβ⟩ := ray_stopped (θ := S.θ i) (hω.reg i) lB neB
  obtain ⟨γ, cγ, mγ, eγ, pγ⟩ := ray_stopped (θ := S.θ i) hY lY away
  have e0 : γ s = β s := by
    have lYs : Ray.live (around hWin (S.z i)) Y s := lY.imp fun _ h => st.le.trans h
    have lBs : Ray.live (around hWin (S.z i)) (S.γ i ω) s := lB.imp fun _ h => st₁.le.trans h
    rw [eγ (mem_Iic.2 st.le), eβ (mem_Iic.2 st₁.le), rayPos_eq hY lYs (away s lYs),
      rayPos_eq (hω.reg i) lBs (neB s lBs), past]
  have link : Linked β γ s t t₁ := by
    intro ε hε
    obtain ⟨n, a, c, a', c', u₀, u₁, v₀, v₁, sa, ac, hc, sa', ac', hc', hu, hv, -, -, e, e', hA⟩ :=
      heights (min ε (min (t - s) (t₁ - s))) (lt_min hε (lt_min (by linarith) (by linarith)))
    have d1 := min_le_left ε (min (t - s) (t₁ - s))
    have d2 := (min_le_right ε (min (t - s) (t₁ - s))).trans (min_le_left _ _)
    have d3 := (min_le_right ε (min (t - s) (t₁ - s))).trans (min_le_right _ _)
    obtain ⟨m, hm⟩ : ∃ m, m = min u₀ v₀ := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = max u₁ v₁ := ⟨_, rfl⟩
    rw [← hm, ← hM] at hA
    have mu : m ≤ u₀ := hm ▸ min_le_left _ _
    have mv : m ≤ v₀ := hm ▸ min_le_right _ _
    have uM : u₁ ≤ M := hM ▸ le_max_left _ _
    have vM : v₁ ≤ M := hM ▸ le_max_right _ _
    have lA : Ray.live (around hWin (S.zs n)) (S.C (.inr i) n ω) M :=
      (hA M ⟨mu.trans (hu.le.trans uM), le_rfl⟩).1
    have neA : ∀ v, Ray.live (around hWin (S.zs n)) (S.C (.inr i) n ω) v →
        (Ray.atClock (around hWin (S.zs n)) (S.C (.inr i) n ω) v).η v ≠ 0 :=
      fun v hv => trace_ne (hω.fineA i n) hv
    obtain ⟨α, cα, mα, eα, pα⟩ := ray_stopped (θ := S.θ i) (hω.regA i n) lA neA
    have selfA : ∀ u, m < u → u < M →
        Goes (S.helper (.inr i) ω) univ (S.helper (.inr i) ω n) ∅ m u := fun u h1 h2 =>
      goes_self n (fun x hx => (hA x hx).1) h1 h2
    refine ⟨α, a, c, a', c', u₀, u₁, v₀, v₁, m, M, cα, mα m, sa, ac, by linarith, sa', ac',
      by linarith, mu, hu, uM, mv, hv, vM, ?_, ?_, fun u hu' => ?_, fun u v h1 h2 h3 h4 => ?_,
      fun u v h1 h2 h3 h4 => ?_⟩
    · rw [pα _ _ hu.le uM, pγ _ _ ac.le (by linarith)]; exact e
    · rw [pα _ _ hv.le vM, pβ _ _ ac'.le (by linarith)]; exact e'
    · rw [eα (mem_Iic.2 hu'.2), eβ (mem_Iic.2 st₁.le)]
      exact (Metric.mem_ball.1 (hA u hu').2.2).trans_le d1
    · exact hω.follow i _ _ _ _ α γ (min m s) t M (hω.regA i n) hY neA away cα cγ eα eγ u v
        (goes_weaken (selfA u h1 h2) (min_le_left _ _))
        (goes_weaken (touchY v h3 h4) (min_le_right _ _)) h2 h4
    · exact hω.follow i _ _ _ _ α β (min m s) t₁ M (hω.regA i n) (hω.reg i) neA neB cα cβ eα eβ u v
        (goes_weaken (selfA u h1 h2) (min_le_left _ _))
        (goes_weaken (touchB v h3 h4) (min_le_right _ _)) h2 h4
  have germ : TipShared (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s := by
    intro b hb
    obtain ⟨g, hg, g', hg', e⟩ := common_start_of_linked cβ cγ st st₁ (mβ s) (mγ s) e0 link
      (fun u v su ut sv vt => pairs β γ cβ cγ eβ eγ u v su ut sv vt)
      (lt_min hb (lt_min st st₁))
    have k1 := min_le_left b (min t t₁)
    have k2 := (min_le_right b (min t t₁)).trans (min_le_left _ _)
    have k3 := (min_le_right b (min t t₁)).trans (min_le_right _ _)
    refine ⟨g, ⟨hg.1, hg.2.trans_le k1⟩, g', ⟨hg'.1, hg'.2.trans_le k1⟩, ?_⟩
    rw [← pγ s g hg.1.le (hg.2.le.trans k2)]
    exact e.trans (pβ s g' hg'.1.le (hg'.2.le.trans k3))
  exact ray_same (hω.reg i) (hω.fine i) hY st st₁ lY lB away germ pairs

/-- **`RayDoubleOnly`**, if the line itself is such a flow line from its tip. -/
theorem rayDoubleOnly_of_touch {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P)
    (line : ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → s ∈ (S.ray i ω).I → ∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
        (S.ray i ω).pos v ∉ S.stopSet i ω s) → S.FromTouchRay i ω s (S.γ i ω) t) :
    RayDoubleOnly P S := by
  filter_upwards [ae_sound P S hS, line] with ω hω h1 i s hs hsI
  have same : ∀ (Y : Ray) (t t₁ : ℝ), S.FromTouchRay i ω s Y t → s < t₁ →
      (∀ v ∈ Icc s t₁, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
        (S.ray i ω).pos v ∉ S.stopSet i ω s) →
      SameUpTo (fun u => (S.ray i ω).piece s u)
        (fun u => (Passage.ray hWin (S.z i) Y S.k (S.θ i)).piece s u) s t₁ t :=
    fun Y t t₁ hY st₁ free => touch_same S hω hY.regular hY.lt st₁
      (hY.free t ⟨hY.lt.le, le_rfl⟩).1 (free t₁ ⟨st₁.le, le_rfl⟩).1 hY.away (hY.past s le_rfl)
      hY.heights hY.touch (h1 i s hs hsI t₁ st₁ free).touch
  refine ⟨h1 i s hs hsI, same, ?_⟩
  rintro Y τ τ' w w' ⟨hsτ, hB, limB, endB⟩ ⟨hsτ', hC, limC, endC⟩ hall
  obtain ⟨t₀, ht₀⟩ := exists_between hsτ'
  have hY := hall t₀ ht₀
  have hout : ∀ {v : ℂ}, (v ∈ S.stopSet i ω s ∨ v ∉ H) → v ∉ H \ S.stopSet i ω s :=
    fun h h' => h.elim h'.2 fun h => h h'.1
  have contB : ∀ u ∈ Ioo s τ, ContinuousOn (S.ray i ω).pos (Icc s u) := fun u hu =>
    continuousOn_rayPos (hω.reg i) (fun v hv => (hB v ⟨hv.1, hv.2.trans_lt hu.2⟩).1)
      fun v hv => trace_ne (hω.fine i) (hB v ⟨hv.1, hv.2.trans_lt hu.2⟩).1
  have contC : ∀ u ∈ Ioo s τ',
      ContinuousOn (Passage.ray hWin (S.z i) Y S.k (S.θ i)).pos (Icc s u) := fun u hu =>
    continuousOn_rayPos hY.regular (fun v hv => (hC v ⟨hv.1, hv.2.trans_lt hu.2⟩).1)
      fun v hv => hY.away v (hC v ⟨hv.1, hv.2.trans_lt hu.2⟩).1
  refine curves_to_contact (G := H \ S.stopSet i ω s) hsτ hsτ' contB contC
    (fun v hv => (hB v hv).2) (fun v hv => (hC v hv).2) limB limC (hout endB) (hout endC)
    (fun a ha b hb h => ?_) fun a ha b hb => ?_
  · have h' := congrArg Curve.finish h
    rw [piece_finish_of_continuousOn _ ha.1.le (contB a ha),
      piece_finish_of_continuousOn _ hb.1.le (contC b hb)] at h'
    exact OnePoint.coe_injective h'
  · exact same Y b a (hall b hb) ha.1 fun v hv => hB v ⟨hv.1, hv.2.trans_lt ha.2⟩

end IGBlueprint.PrintedIV.P18
