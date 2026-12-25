import IGBlueprint.Lib.PrintedP4DiskUnique

/-!
Two paths with a common start, each followed by helper passages which run together, are the same curve up
to the time one of them ends. This is the path argument of the last sentence of Theorem 1.8, without the
lines: the starts on the real line and from inside both feed it.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N28_4Fin

/-- A passage whose path is continuous, and locally injective at every time before `T`. -/
structure ArcsTo (a : Passage) (T : ℝ) : Prop where
  cont : Continuous a.pos
  inj : ∀ s < T, ∃ d > 0, InjOn a.pos (Icc (s-d) (s+d))

theorem ArcsTo.moves {a : Passage} {T s u : ℝ} (h : ArcsTo a T) (uT : u ≤ T) : Moves a.pos s u := by
  intro p q _ hpq hqu hc
  obtain ⟨d, hd, hinj⟩ := h.inj ((p+q)/2) (by linarith)
  set m := (p+q)/2 with hm
  set y := min (m+d) q with hy
  have my : m < y := lt_min (by linarith) (by rw [hm]; linarith)
  have e1 : a.pos y = a.pos p := hc y ⟨by linarith [my, show p < m by rw [hm]; linarith], min_le_right _ _⟩
  have e2 : a.pos m = a.pos p := hc m ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have := hinj ⟨by linarith, min_le_left _ _⟩ ⟨by linarith, by linarith⟩ (e1.trans e2.symm)
  linarith

/-- Two changes of clock into a locally injective path, with the same start, agree. -/
theorem clk_unique_arcs {B : Passage} {T : ℝ} (hB : ArcsTo B T) {A : ℝ → ℂ} {s m : ℝ} {ρ sg : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc s m)) (hsg : ContinuousOn sg (Icc s m)) (h0 : ρ s = sg s)
    (eρ : EqOn (B.pos ∘ ρ) A (Icc s m)) (esg : EqOn (B.pos ∘ sg) A (Icc s m))
    (hT : ∀ x ∈ Ico s m, ρ x < T) : EqOn ρ sg (Icc s m) := by
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {x | ρ x = sg x}) ?_ h0 ?_
  · have := (hρ.sub hsg).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℝ)))
    convert this using 1
    ext x
    simp [sub_eq_zero, and_comm]
  · rintro x ⟨hx, hxm⟩
    obtain ⟨δ, hδ, hinj⟩ := hB.inj (ρ x) (hT x hxm)
    have hxI : x ∈ Icc s m := Ico_subset_Icc_self hxm
    have hsub : Icc s m ∈ 𝓝[>] x :=
      mem_of_superset (Ioo_mem_nhdsGT hxm.2) fun y hy => ⟨hxm.1.trans hy.1.le, hy.2.le⟩
    have nhds : Icc (ρ x - δ) (ρ x + δ) ∈ 𝓝 (ρ x) := Icc_mem_nhds (by linarith) (by linarith)
    have h1 : ∀ᶠ y in 𝓝[>] x, ρ y ∈ Icc (ρ x - δ) (ρ x + δ) :=
      ((hρ x hxI).mono_of_mem_nhdsWithin hsub) nhds
    have h2 : ∀ᶠ y in 𝓝[>] x, sg y ∈ Icc (ρ x - δ) (ρ x + δ) := by
      have nhds' : Icc (ρ x - δ) (ρ x + δ) ∈ 𝓝 (sg x) := by
        have e : ρ x = sg x := hx
        rwa [← e]
      exact ((hsg x hxI).mono_of_mem_nhdsWithin hsub) nhds'
    filter_upwards [h1, h2, hsub] with y y1 y2 y3
    exact hinj y1 y2 ((eρ y3).trans (esg y3).symm)

/-- **One step past a pair up to which two paths agree.** Both paths are, near that pair, pieces of
two passages which share their stretches until one of them ends. -/
theorem step_arcs {β γ : ℝ → ℂ} (hβ : Continuous β) (hγ : Continuous γ) {s t t₁ u v : ℝ}
    (mβ : Moves β s t₁) (mγ : Moves γ s t) {ψ : ℝ → ℝ} (hψ : Clk2 β γ s u s v ψ)
    (su : s < u) (ut : u < t₁) (vt : v < t)
    {A B : Passage} {T T' : ℝ} (hA : ArcsTo A T) (hB : ArcsTo B T') {z : ℂ} {a b a' b' : ℝ}
    (au : a < u) (ub : u < b) (av : a' < v) (vb : v < b')
    {φ χ : ℝ → ℝ} {α₁ α₂ α₁' α₂' : ℝ} {βl γl : ℝ → ℂ}
    (hβl : Continuous βl) (hγl : Continuous γl)
    (hφ : Clk2 βl A.pos a b α₁ α₂ φ) (hχ : Clk2 γl B.pos a' b' α₁' α₂' χ)
    (eβ : ∀ y ≤ min b t₁, βl y = β y + z) (eγ : ∀ y ≤ min b' t, γl y = γ y + z)
    (αT : α₂ < T) (αT' : α₂' < T')
    (H : ∀ s₀ t₀ u₀ v₀ : ℝ, s₀ < u₀ → u₀ ≤ T → t₀ < v₀ → v₀ ≤ T' →
      A.piece s₀ u₀ = B.piece t₀ v₀ → ∃ u v, u ≤ T ∧ v ≤ T' ∧ s₀ < u ∧ t₀ < v ∧
        A.piece s₀ u = B.piece t₀ v ∧ A.pos u = B.pos v ∧ (u = T ∨ v = T')) :
    ∃ u' v' ψ', u < u' ∧ u' ≤ t₁ ∧ v < v' ∧ v' ≤ t ∧ Clk2 β γ s u' s v' ψ' := by
  have hsv : s < v := by
    rw [← hψ.left, ← hψ.right]
    exact hψ.mono (left_mem_Icc.2 su.le) (right_mem_Icc.2 su.le) su
  obtain ⟨p, hp2⟩ : ∃ p, max s a < p ∧ p < u ∧ a' < ψ p := by
    have h1 : ∀ᶠ y in 𝓝[<] u, a' < ψ y := by
      have h2 : ContinuousWithinAt ψ (Iio u) u := by
        refine (hψ.cont u (right_mem_Icc.2 su.le)).mono_of_mem_nhdsWithin ?_
        exact mem_of_superset (Ioo_mem_nhdsLT su) Ioo_subset_Icc_self
      exact h2.eventually (lt_mem_nhds (hψ.right.symm ▸ av))
    have h3 : ∀ᶠ y in 𝓝[<] u, y ∈ Ioo (max s a) u := Ioo_mem_nhdsLT (max_lt su au)
    obtain ⟨p, q1, q2⟩ := (h1.and h3).exists
    exact ⟨p, q2.1, q2.2, q1⟩
  obtain ⟨hpa, hpu, hpa'⟩ := hp2
  have hsp : s ≤ p := (le_max_left _ _).trans hpa.le
  have hap : a ≤ p := (le_max_right _ _).trans hpa.le
  have hpv : ψ p < v := by
    rw [← hψ.right]
    exact hψ.mono ⟨hsp, hpu.le⟩ (right_mem_Icc.2 su.le) hpu
  have hφab : Icc p u ⊆ Icc a b := Icc_subset_Icc hap ub.le
  have hχab : Icc (ψ p) v ⊆ Icc a' b' := Icc_subset_Icc hpa'.le vb.le
  have hb0 : Continuous fun y => β y + z := hβ.add continuous_const
  have hg0 : Continuous fun y => γ y + z := hγ.add continuous_const
  have cA : Clk2 (fun y => β y + z) A.pos p u (φ p) (φ u) φ :=
    ⟨hφ.mono.mono hφab, hφ.cont.mono hφab, rfl, rfl, fun y hy =>
      (hφ.pos (hφab hy)).trans (eβ y (le_min (hy.2.trans ub.le) (hy.2.trans ut.le)))⟩
  have cB : Clk2 (fun y => γ y + z) B.pos (ψ p) v (χ (ψ p)) (χ v) χ :=
    ⟨hχ.mono.mono hχab, hχ.cont.mono hχab, rfl, rfl, fun y hy =>
      (hχ.pos (hχab hy)).trans (eγ y (le_min (hy.2.trans vb.le) (hy.2.trans vt.le)))⟩
  have cψ : Clk2 (fun y => β y + z) (fun y => γ y + z) p u (ψ p) v ψ :=
    ⟨(hψ.restrict hsp le_rfl).mono, (hψ.restrict hsp le_rfl).cont, rfl, hψ.right,
      fun y hy => congrArg (· + z) (hψ.pos ⟨hsp.trans hy.1, hy.2⟩)⟩
  have s0 : φ p < φ u := hφ.mono (hφab (left_mem_Icc.2 hpu.le))
    (hφab (right_mem_Icc.2 hpu.le)) hpu
  have t0 : χ (ψ p) < χ v := hχ.mono (hχab (left_mem_Icc.2 hpv.le))
    (hχab (right_mem_Icc.2 hpv.le)) hpv
  have hφuα : φ u ≤ α₂ := (hφ.maps (au.trans ub).le ⟨au.le, ub.le⟩).2
  have hχvα : χ v ≤ α₂' := (hχ.maps (av.trans vb).le ⟨av.le, vb.le⟩).2
  have hAB : A.piece (φ p) (φ u) = B.piece (χ (ψ p)) (χ v) := by
    have e1 := cA.piece hb0 hA.cont hpu
    have e2 := cB.piece hg0 hB.cont hpv
    have e3 := cψ.piece hb0 hg0 hpu
    show (bare A.pos).piece (φ p) (φ u) = (bare B.pos).piece (χ (ψ p)) (χ v)
    rw [← e1, ← e2, e3]
  obtain ⟨uu, vv, uuT, vvT, huu, hvv, hpiece, -, hend⟩ :=
    H _ _ _ _ s0 (hφuα.trans αT.le) t0 (hχvα.trans αT'.le) hAB
  obtain ⟨ρ, mρ⟩ := clk_of_cost hA.cont hB.cont huu hvv (hA.moves uuT) (hB.moves vvT)
    (cost_of_eq (by rw [← piece_rawSeg, ← piece_rawSeg]; exact hpiece))
  obtain ⟨sg, msg⟩ := clk_of_cost hA.cont hB.cont s0 t0 (hA.moves (hφuα.trans αT.le))
    (hB.moves (hχvα.trans αT'.le)) (cost_of_eq (by rw [← piece_rawSeg, ← piece_rawSeg]; exact hAB))
  have ρm := mρ.mono
  have ρc := mρ.cont
  have ρs := mρ.left
  have ρu := mρ.right
  have ρp := mρ.pos
  have sgm := msg.mono
  have sgc := msg.cont
  have sgs := msg.left
  have sgu := msg.right
  have sgp := msg.pos
  have huni : EqOn ρ sg (Icc (φ p) (min uu (φ u))) := by
    refine clk_unique_arcs hB (ρc.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (sgc.mono (Icc_subset_Icc_right (min_le_right _ _))) (ρs.trans sgs.symm)
      (ρp.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (sgp.mono (Icc_subset_Icc_right (min_le_right _ _))) fun x hx => ?_
    have hxu : x < uu := hx.2.trans_le (min_le_left _ _)
    exact (ρm ⟨hx.1, hxu.le⟩ (right_mem_Icc.2 huu.le) hxu).trans_le (ρu ▸ vvT)
  have huu' : φ u < uu := by
    by_contra hcon
    have hle := not_lt.1 hcon
    have h1 : vv ≤ χ v := by
      have h2 := huni (x := uu) ⟨huu.le, le_min le_rfl hle⟩
      rw [← ρu, h2, ← sgu]
      exact sgm.monotoneOn ⟨huu.le, hle⟩ (right_mem_Icc.2 s0.le) hle
    rcases hend with h | h
    · linarith
    · linarith
  have hρu : ρ (φ u) = χ v := by
    rw [huni (x := φ u) ⟨s0.le, le_min huu'.le le_rfl⟩, sgu]
  -- a later point of the shared stretch, still inside both charts
  set mb := min b t₁ with hmb
  set mb' := min b' t with hmb'
  have humb : u < mb := lt_min ub ut
  have hvmb : v < mb' := lt_min vb vt
  have hφmb : φ u < φ mb := hφ.mono ⟨au.le, ub.le⟩ ⟨(au.trans humb).le, min_le_left _ _⟩ humb
  have hχmb : χ v < χ mb' := hχ.mono ⟨av.le, vb.le⟩ ⟨(av.trans hvmb).le, min_le_left _ _⟩ hvmb
  obtain ⟨w, hw1, hw2⟩ : ∃ w, ρ w < χ mb' ∧ w ∈ Ioo (φ u) (min uu (φ mb)) := by
    have h2 : ContinuousWithinAt ρ (Ioi (φ u)) (φ u) := by
      refine (ρc (φ u) ⟨s0.le, huu'.le⟩).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Ioo_mem_nhdsGT huu') fun y hy => ⟨s0.le.trans hy.1.le, hy.2.le⟩
    have h1 : ∀ᶠ y in 𝓝[>] (φ u), ρ y < χ mb' :=
      h2.eventually (gt_mem_nhds (hρu.symm ▸ hχmb))
    have h3 : ∀ᶠ y in 𝓝[>] (φ u), y ∈ Ioo (φ u) (min uu (φ mb)) :=
      Ioo_mem_nhdsGT (lt_min huu' hφmb)
    exact (h1.and h3).exists
  have hwuu : w ≤ uu := hw2.2.le.trans (min_le_left _ _)
  have hwmb : w ≤ φ mb := hw2.2.le.trans (min_le_right _ _)
  have hρw : χ v < ρ w := hρu ▸ ρm ⟨s0.le, huu'.le⟩ ⟨s0.le.trans hw2.1.le, hwuu⟩ hw2.1
  -- the two times of the paths
  obtain ⟨u', hu', hu'w⟩ : ∃ y ∈ Icc u mb, φ y = w :=
    intermediate_value_Icc humb.le (hφ.cont.mono (Icc_subset_Icc au.le (min_le_left _ _)))
      ⟨hw2.1.le, hwmb⟩
  obtain ⟨v', hv', hv'w⟩ : ∃ y ∈ Icc v mb', χ y = ρ w :=
    intermediate_value_Icc hvmb.le (hχ.cont.mono (Icc_subset_Icc av.le (min_le_left _ _)))
      ⟨hρw.le, hw1.le⟩
  have huu1 : u < u' := by
    refine lt_of_le_of_ne hu'.1 fun e => ?_
    rw [← e] at hu'w; linarith [hw2.1]
  have hvv1 : v < v' := by
    refine lt_of_le_of_ne hv'.1 fun e => ?_
    rw [← e] at hv'w; linarith
  have hut : u' ≤ t₁ := hu'.2.trans (min_le_right _ _)
  have hvt : v' ≤ t := hv'.2.trans (min_le_right _ _)
  have h1ab : Icc u u' ⊆ Icc a b := Icc_subset_Icc au.le (hu'.2.trans (min_le_left _ _))
  have h2ab : Icc v v' ⊆ Icc a' b' := Icc_subset_Icc av.le (hv'.2.trans (min_le_left _ _))
  have dA : Clk2 (fun y => β y + z) A.pos u u' (φ u) w φ :=
    ⟨hφ.mono.mono h1ab, hφ.cont.mono h1ab, rfl, hu'w, fun y hy =>
      (hφ.pos (h1ab hy)).trans (eβ y (le_min ((h1ab hy).2) (hy.2.trans hut)))⟩
  have dB : Clk2 (fun y => γ y + z) B.pos v v' (χ v) (ρ w) χ :=
    ⟨hχ.mono.mono h2ab, hχ.cont.mono h2ab, rfl, hv'w, fun y hy =>
      (hχ.pos (h2ab hy)).trans (eγ y (le_min ((h2ab hy).2) (hy.2.trans hvt)))⟩
  have hsub : Icc (φ u) w ⊆ Icc (φ p) uu := Icc_subset_Icc s0.le hwuu
  have dρ : Clk2 A.pos B.pos (φ u) w (χ v) (ρ w) ρ :=
    ⟨ρm.mono hsub, ρc.mono hsub, hρu, rfl, ρp.mono hsub⟩
  have hnew : (bare fun y => β y + z).piece u u' = (bare fun y => γ y + z).piece v v' := by
    have e1 := dA.piece hb0 hA.cont huu1
    have e2 := dB.piece hg0 hB.cont hvv1
    have e3 := dρ.piece hA.cont hB.cont hw2.1
    rw [e1, e2, e3]
  have mb1 : Moves (fun y => β y + z) u u' := fun p q h1 h2 h3 hc =>
    mβ p q (su.le.trans h1) h2 (h3.trans hut) fun y hy => add_right_cancel (hc y hy)
  have mg1 : Moves (fun y => γ y + z) v v' := fun p q h1 h2 h3 hc =>
    mγ p q (hsv.le.trans h1) h2 (h3.trans hvt) fun y hy => add_right_cancel (hc y hy)
  rw [piece_rawSeg _ hb0, piece_rawSeg _ hg0] at hnew
  obtain ⟨τ, hτ⟩ := clk_of_cost hb0 hg0 huu1 hvv1 mb1 mg1 (cost_of_eq hnew)
  set ψ' : ℝ → ℝ := fun y => if y ≤ u then ψ y else τ y with hψ'
  have left : EqOn ψ' ψ (Icc s u) := fun y hy => if_pos hy.2
  have right : EqOn ψ' τ (Icc u u') := fun y hy => by
    rcases hy.1.eq_or_lt with h | h
    · subst h
      rw [hψ']; simp only [le_refl, if_true]
      rw [hψ.right, hτ.left]
    · exact if_neg (not_le.2 h)
  have hU : Icc s u' = Icc s u ∪ Icc u u' := (Icc_union_Icc_eq_Icc su.le huu1.le).symm
  refine ⟨u', v', ψ', huu1, hut, hvv1, hvt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    exact (hψ.mono.congr left.symm).union (hτ.mono.congr right.symm)
      (isGreatest_Icc su.le) (isLeast_Icc huu1.le)
  · rw [hU]
    exact (hψ.cont.congr left).union_of_isClosed (hτ.cont.congr right) isClosed_Icc isClosed_Icc
  · rw [left (left_mem_Icc.2 su.le), hψ.left]
  · rw [right (right_mem_Icc.2 huu1.le), hτ.right]
  · intro y hy
    rw [hU] at hy
    rcases hy with hy | hy
    · show γ (ψ' y) = β y
      rw [left hy]; exact hψ.pos hy
    · show γ (ψ' y) = β y
      rw [right hy]; exact add_right_cancel (hτ.pos hy)

/-- At the times `u` of `β` and `v` of `γ`: a helper passage runs `β` around `u`, one runs `γ` around `v`
(after the translation by `z` and a change of clock), and the two helpers, up to the ends `T` and `T'` of
their ranges, leave every common stretch together. -/
def HelperFollow (β γ : ℝ → ℂ) (t t₁ u v : ℝ) : Prop :=
  ∃ (A B : Passage) (z : ℂ) (a b a' b' T T' : ℝ) (φ χ : ℝ → ℝ) (α₁ α₂ α₁' α₂' : ℝ) (βl γl : ℝ → ℂ),
    ArcsTo A T ∧ ArcsTo B T' ∧ a < u ∧ u < b ∧ a' < v ∧ v < b' ∧ Continuous βl ∧ Continuous γl ∧
    Clk2 βl A.pos a b α₁ α₂ φ ∧ Clk2 γl B.pos a' b' α₁' α₂' χ ∧
    (∀ y ≤ min b t₁, βl y = β y + z) ∧ (∀ y ≤ min b' t, γl y = γ y + z) ∧ α₂ < T ∧ α₂' < T' ∧
    ∀ s₀ t₀ u₀ v₀ : ℝ, s₀ < u₀ → u₀ ≤ T → t₀ < v₀ → v₀ ≤ T' → A.piece s₀ u₀ = B.piece t₀ v₀ →
      ∃ u v, u ≤ T ∧ v ≤ T' ∧ s₀ < u ∧ t₀ < v ∧ A.piece s₀ u = B.piece t₀ v ∧ A.pos u = B.pos v ∧
        (u = T ∨ v = T')

/-- **The path theorem.** A common germ at `s` and helpers at every common pair of times give the same
curve from `s` up to the end of one of the two. -/
theorem path_same {β γ : ℝ → ℂ} (hβ : Continuous β) (hγ : Continuous γ) {s t t₁ : ℝ} (st : s < t)
    (st₁ : s < t₁)
    (germ : ∃ g g' : ℝ, s < g ∧ s < g' ∧ Moves β s (max t₁ g') ∧ Moves γ s (max t g) ∧
      (bare γ).piece s g = (bare β).piece s g')
    (follow : ∀ u v ψ, s < u → u < t₁ → s < v → v < t → Clk2 β γ s u s v ψ →
      HelperFollow β γ t t₁ u v) :
    (∃ u ∈ Ioc s t₁, (bare β).piece s u = (bare γ).piece s t) ∨
      (∃ u ∈ Ioc s t, (bare γ).piece s u = (bare β).piece s t₁) := by
  obtain ⟨tg, tg', htg, htg', mβ', mγ', heq⟩ := germ
  set MY := max t tg with hMY
  set MZ := max t₁ tg' with hMZ
  have mγ : ∀ u ≤ MY, Moves γ s u := fun u hu p q a h2 h3 => mγ' p q a h2 (h3.trans hu)
  have mβ : ∀ u ≤ MZ, Moves β s u := fun u hu p q a h2 h3 => mβ' p q a h2 (h3.trans hu)
  have tgM : tg ≤ MY := le_max_right _ _
  have tgM' : tg' ≤ MZ := le_max_right _ _
  have tM : t ≤ MY := le_max_left _ _
  have tM' : t₁ ≤ MZ := le_max_left _ _
  have germ : matchCost (rawSeg β hβ s tg') (rawSeg γ hγ s tg) = 0 := by
    refine cost_of_eq ?_
    rw [← piece_rawSeg, ← piece_rawSeg, heq]
  obtain ⟨ψ₀, h₀⟩ := clk_of_cost hβ hγ htg' htg (mβ tg' tgM') (mγ tg tgM) germ
  obtain ⟨u₀, hv0t, hu0⟩ : ∃ u, ψ₀ u < t ∧ u ∈ Ioo s (min tg' t₁) := by
    have hm : s < min tg' t₁ := lt_min htg' st₁
    have h2 : ContinuousWithinAt ψ₀ (Ioi s) s := by
      refine (h₀.cont s (left_mem_Icc.2 htg'.le)).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Ioo_mem_nhdsGT htg') fun y hy => ⟨hy.1.le, hy.2.le⟩
    have h1 : ∀ᶠ y in 𝓝[>] s, ψ₀ y < t :=
      h2.eventually (gt_mem_nhds (h₀.left.symm ▸ st))
    have h3 : ∀ᶠ y in 𝓝[>] s, y ∈ Ioo s (min tg' t₁) := Ioo_mem_nhdsGT hm
    exact (h1.and h3).exists
  set v₀ := ψ₀ u₀ with hv₀
  have u0tg : u₀ ≤ tg' := hu0.2.le.trans (min_le_left _ _)
  have u0t : u₀ ≤ t₁ := hu0.2.le.trans (min_le_right _ _)
  have sv0 : s < v₀ := by
    have := h₀.mono (left_mem_Icc.2 htg'.le) ⟨hu0.1.le, u0tg⟩ hu0.1
    rwa [h₀.left] at this
  have h00 : Clk2 β γ s u₀ s v₀ ψ₀ := by
    have := h₀.restrict (a := s) le_rfl u0tg
    rwa [h₀.left] at this
  -- the largest pair
  set K : Set (ℝ × ℝ) := (Icc u₀ t₁ ×ˢ Icc v₀ t) ∩
    {p | matchCost (rawSeg β hβ s p.1) (rawSeg γ hγ s p.2) = 0} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (cont_cost ((cont_rawSeg hβ s).comp continuous_fst)
      ((cont_rawSeg hγ s).comp continuous_snd)) continuous_const)
  have inK : ∀ u v ψ, u₀ ≤ u → u ≤ t₁ → v₀ ≤ v → v ≤ t → Clk2 β γ s u s v ψ → (u,v) ∈ K := by
    intro u v ψ a1 a2 a3 a4 h
    refine ⟨⟨⟨a1, a2⟩, a3, a4⟩, cost_of_eq ?_⟩
    rw [← piece_rawSeg, ← piece_rawSeg]
    exact h.piece hβ hγ (hu0.1.trans_le a1)
  obtain ⟨⟨u, v⟩, hmem, hmax⟩ := hKc.exists_isMaxOn
    ⟨_, inK u₀ v₀ ψ₀ le_rfl u0t le_rfl hv0t.le h00⟩ (continuous_fst.add continuous_snd).continuousOn
  obtain ⟨⟨⟨au, ut⟩, av, vt⟩, hcost⟩ := hmem
  dsimp only at au ut av vt hcost
  have su : s < u := hu0.1.trans_le au
  have sv : s < v := sv0.trans_le av
  obtain ⟨ψ, hψ⟩ := clk_of_cost hβ hγ su sv (mβ u (ut.trans tM')) (mγ v (vt.trans tM)) hcost
  have hpiece := hψ.piece hβ hγ su
  rcases ut.eq_or_lt with e | ut'
  · exact Or.inr ⟨v, ⟨sv, vt⟩, by rw [← hpiece, e]⟩
  rcases vt.eq_or_lt with e | vt'
  · exact Or.inl ⟨u, ⟨su, ut⟩, by rw [hpiece, e]⟩
  exfalso
  obtain ⟨A, B, z, a, b, a', b', T, T', φ, χ, α₁, α₂, α₁', α₂', βl, γl, hA, hB, aa, bb, aa', bb',
    hβl, hγl, hφ, hχ, eβ, eγ, αT, αT', H⟩ := follow u v ψ su ut' sv vt' hψ
  obtain ⟨u', v', ψ', uu, u't, vv, v't, hψ'⟩ :=
    step_arcs hβ hγ (mβ t₁ tM') (mγ t tM) hψ su ut' vt' hA hB (z := z) aa bb aa' bb'
      hβl hγl hφ hχ eβ eγ αT αT' H
  have := hmax (inK u' v' ψ' (au.trans uu.le) u't (av.trans vv.le) v't hψ')
  change u' + v' ≤ u + v at this
  linarith

end IGBlueprint.PrintedIV
