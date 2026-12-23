import IGBlueprint.Lib.N27_5FinIn
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N29_7FinCell

/-!
# Node 43.1: two rays on one path have the same lift

`matched_in`: two passages which come in on a common piece have equal heights there, if both have
short helpers and the rule of first contacts holds for all pairs of helpers (the proof is that of
`N27_5Fin.matched_in`, with only the facts it uses). `index_eq_zero`: if a ray is matched with the
same ray with a shifted lift, then the shift is zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N25_6Fin

variable {k : ℝ} {a b : Passage} {s t u : ℝ}

/-- **Common incoming pieces are matched.** -/
theorem matched_in {c c' : ℕ → Passage} (wp : ∀ i, IsPath (c i)) (wp' : ∀ j, IsPath (c' j))
    (wf : ∀ i j T s t, (c i).firstAt (c' j) T s t → (c i).rule (c' j) k s t) {α β α' β' : ℝ} (ha : Help a c k α β) (hb : Help b c' k α' β')
    (hα : α < s) (hβ : s < β) (hα' : α' < t) (hβ' : t < β') (hk : chi k ≠ 0)
    (pa : IsPath a) (pb : IsPath b) (hs : a.fresh s) (ht : b.fresh t) (hin : a.sameIn b s t) :
    a.matchedIn b k s t := by
  have hsI := fresh_mem hs
  have htI := fresh_mem ht
  obtain ⟨u₀, hu₀, ρ, hρ, hF⟩ := fol_in pa pb hsI htI hin
  obtain ⟨p', S₀, k1', k2, k3, k4, fa⟩ := exists_freshInterval pa hs (max_lt hu₀ hα) hβ
  have k1 : u₀ < p' := (le_max_left _ _).trans_lt k1'
  have k1a : α < p' := (le_max_right _ _).trans_lt k1'
  obtain ⟨q', T₀, l1, l2, l3, l4, fb⟩ := exists_freshInterval pb ht hα' hβ'
  obtain ⟨u₁, hu₁, hu₁'⟩ : ∃ u₁ ∈ Ioo p' s, ρ u₁ > q' := by
    have h1 : ContinuousWithinAt ρ (Icc u₀ s) s := hF.cont s ⟨hu₀.le, le_rfl⟩
    have h2 : ∀ᶠ y in 𝓝[<] s, ρ y > q' := by
      have h3 : 𝓝[<] s ≤ 𝓝[Icc u₀ s] s := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hu₀]; exact nhdsWithin_mono _ Ico_subset_Icc_self
      refine (h1.mono_left h3).eventually (lt_mem_nhds ?_)
      rw [hρ]; exact l2
    obtain ⟨y, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT k2)).exists
    exact ⟨y, h4, h3⟩
  have hF₁ : Fol a.pos b.pos u₁ s ρ := hF.mono' (k1.trans hu₁.1).le le_rfl
  have cρ := hF₁.cont
  have mρ := hF₁.mono
  have rρ : ∀ y ∈ Icc u₁ s, ρ y ∈ Icc q' t := fun y hy =>
    ⟨hu₁'.le.trans (mρ.monotoneOn ⟨le_rfl, hu₁.2.le⟩ hy hy.1), by
      rw [← hρ]; exact mρ.monotoneOn hy ⟨hu₁.2.le, le_rfl⟩ hy.2⟩
  set e₀ := u₁ + (s - u₁) / 5 with he₀
  set e₁ := u₁ + 2 * (s - u₁) / 5 with he₁
  set e₂ := u₁ + 3 * (s - u₁) / 5 with he₂
  set e₃ := u₁ + 4 * (s - u₁) / 5 with he₃
  have hsu := hu₁.2
  have m0 : e₀ ∈ Icc u₁ s := ⟨by linarith, by linarith⟩
  have m1 : e₁ ∈ Icc u₁ s := ⟨by linarith, by linarith⟩
  have m2 : e₂ ∈ Icc u₁ s := ⟨by linarith, by linarith⟩
  have m3 : e₃ ∈ Icc u₁ s := ⟨by linarith, by linarith⟩
  have r1 : ρ e₁ < ρ e₂ := mρ m1 m2 (by linarith)
  have r2 : ρ e₂ < ρ e₃ := mρ m2 m3 (by linarith)
  have em : ∀ {y}, y ∈ Icc u₁ s → y ∈ Icc p' S₀ := fun hy => ⟨hu₁.1.le.trans hy.1, hy.2.trans k3.le⟩
  have em' : ∀ {y}, y ∈ Icc u₁ s → ρ y ∈ Icc q' T₀ := fun hy =>
    ⟨(rρ _ hy).1, (rρ _ hy).2.trans l3.le⟩
  have ia := injOn_fresh fa
  have hne : a.pos e₀ ≠ a.pos e₁ := fun he => by
    have := ia (em m0) (em m1) he; linarith
  obtain ⟨N, N', hN, hN', hx, hx', hNN⟩ := t2_separation hne
  -- the helper of `b` merges inside the piece
  obtain ⟨j, t₂, ht₂, τ, g1, g2, g3, g4, g5⟩ := hb (ρ e₁) (ρ e₂) (ρ e₃)
    (l1.trans_le (em' m1).1) ((em' m3).2.trans_lt l4) r1 r2
    (fresh_sub fb (em' m1).1 (r1.trans r2) (em' m3).2) N' (hN'.mem_nhds (by rw [hF₁.pos _ m1]; exact hx'))
  have t2v : t₂ < ρ e₃ := ht₂.2.trans r2
  obtain ⟨s₂, hs₂, hs₂t⟩ : ∃ s₂ ∈ Ioo e₁ e₂, ρ s₂ = t₂ := by
    obtain ⟨y, hy, h1⟩ := intermediate_value_Icc (show e₁ ≤ e₂ by linarith)
      (cρ.mono (Icc_subset_Icc m1.1 m2.2)) ⟨ht₂.1.le, ht₂.2.le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, h1⟩
    · rintro rfl; linarith [ht₂.1]
    · rintro rfl; linarith [ht₂.2]
  have ms₂ : s₂ ∈ Icc u₁ s := ⟨m1.1.trans hs₂.1.le, hs₂.2.le.trans m2.2⟩
  have w0 : t₂ ∈ Icc t₂ (ρ e₃) := ⟨le_rfl, t2v.le⟩
  have hcon : a.pos s₂ = (c' j).pos (τ t₂) := by rw [g1.pos t₂ w0, ← hs₂t, hF₁.pos s₂ ms₂]
  -- the helper of `a`
  obtain ⟨i, p, -, S, hS, σ, A, hps, hsS, -⟩ := exists_tail ha (k1a.trans hu₁.1).le
    ((em m3).2.trans_lt k4) pa wp hN (show u₁ < e₀ by linarith)
    (show e₀ < s₂ by linarith [hs₂.1]) (show s₂ < e₃ by linarith [hs₂.2])
    (fresh_sub fa hu₁.1.le (by linarith) (em m3).2) hx (show e₀ < s₂ by linarith [hs₂.1])
  have is : s₂ ∈ Icc e₀ S := ⟨A.lt₀.le.trans hps.le, hsS.le⟩
  have hfirst : (c i).firstAt (c' j) (σ S) (σ s₂) (τ t₂) := by
    refine ⟨A.fr'.2.1 (A.track.maps A.mS), A.track.mono is A.mS hsS,
      isolated_of_fresh (wp i) A.fr' (A.track.maps is), g4.2.2 _ (g1.maps w0), ?_, disjoint_left.2 ?_⟩
    · rw [A.track.pos _ is, hcon]
    · rintro _ ⟨z, ⟨hzI, hz⟩, rfl⟩ ⟨y, ⟨hyI, hy⟩, he⟩
      rcases A.past_sub ⟨A.lt.le, le_rfl⟩ hyI hy with h1 | ⟨w, hw, rfl⟩
      · exact disjoint_left.1 hNN h1 (he ▸ g3 (mem_earlier hzI (le_of_lt hz)))
      · have hw' : w ∈ Icc u₁ s := ⟨m0.1.trans (A.lt₀.le.trans hw.1), hw.2.trans (hS.le.trans m3.2)⟩
        rw [A.track.pos w ⟨A.lt₀.le.trans hw.1, hw.2⟩, ← hF₁.pos w hw'] at he
        exact disjoint_left.1 g5 ⟨z, ⟨hzI, hz⟩, rfl⟩ (he ▸ mem_earlier (fb.2.1 (em' hw'))
          (mρ.monotoneOn hw' m3 (hw.2.trans hS.le)))
  have hrule := wf i j _ _ _ hfirst
  have ta := A.twin hk pa (wp i) (x := s₂) ⟨by linarith [hs₂.1], hsS⟩
  have c1 : Co (c i).pos a.pos (σ s₂) s₂ := ta.symm.co
  have c2 : Co a.pos b.pos s₂ t₂ :=
    ⟨s, by linarith [hs₂.2, m2.2], ρ, hs₂t, hF₁.mono' ms₂.1 le_rfl⟩
  have c3 : Co b.pos (c' j).pos t₂ (τ t₂) := ⟨ρ e₃, t2v, τ, rfl, g1.cont, g1.mono, g1.pos⟩
  have jI : τ t₂ ∈ (c' j).I := g4.2.1 (g1.maps w0)
  have o1 : OutT (c i) (c' j) k (σ s₂) (τ t₂) := (matchedOut_iff (wp i) (wp' j)
    (A.fr'.2.1 (A.track.maps is)) jI).1 (matchedOut_of_rule (wp i) (wp' j)
      (A.fr'.2.1 (A.track.maps is)) jI hrule ((c1.trans c2).trans c3))
  have o2 : OutT b (c' j) k t₂ (τ t₂) := ⟨ρ e₃, t2v, τ, rfl, g1⟩
  obtain ⟨v, hv, ρ', hρ', tr⟩ := (ta.outT (k := k)).trans (o1.trans o2.symm)
  -- the two clocks agree on a short piece
  have hs₂s : s₂ < s := by linarith [hs₂.2, m2.2]
  have t2T : t₂ < T₀ := by rw [← hs₂t]; exact (rρ _ ms₂).2.trans_lt l3
  obtain ⟨v', hv1, hv2, hv3, hv4⟩ : ∃ v' > s₂, v' ≤ v ∧ v' ≤ s ∧ ρ' v' < T₀ := by
    have h1 : ContinuousWithinAt ρ' (Icc s₂ v) s₂ := tr.cont s₂ ⟨le_rfl, hv.le⟩
    have h2 : 𝓝[>] s₂ ≤ 𝓝[Icc s₂ v] s₂ := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hv]; exact nhdsWithin_mono _ Ioc_subset_Icc_self
    obtain ⟨y, h3, h4⟩ := (((h1.mono_left h2).eventually (gt_mem_nhds (hρ' ▸ t2T))).and
      (Ioo_mem_nhdsGT (lt_min hv hs₂s))).exists
    exact ⟨y, h4.1, h4.2.le.trans (min_le_left _ _), h4.2.le.trans (min_le_right _ _), h3⟩
  have hgood : Track a b k s₂ v' ρ := by
    have tr' := tr.mono' le_rfl hv2
    refine tr'.congr fun y hy => ?_
    have hy' : y ∈ Icc u₁ s := ⟨ms₂.1.trans hy.1, hy.2.trans hv3⟩
    have h1 := tr'.maps hy
    rw [hρ'] at h1
    refine injOn_fresh fb (em' hy') ⟨?_, h1.2.trans hv4.le⟩ ?_
    · refine le_trans ?_ h1.1
      rw [← hs₂t]; exact (rρ _ ms₂).1
    · rw [hF₁.pos y hy', tr'.pos y hy]
  have hfin := track_along (k := k) pa pb hs₂s
    ((Icc_subset_Icc ms₂.1 le_rfl).trans fun y hy => fa.2.1 (em hy))
    (fun y hy => fb.2.1 (em' ⟨ms₂.1.trans hy.1, hy.2⟩)) (hF₁.mono' ms₂.1 le_rfl) ⟨hv1, hv3⟩ hgood
  exact (matchedIn_iff pa pb hsI htI).2 ⟨s₂, hs₂s, ρ, hρ, hfin⟩


/-! ### A ray with a shifted lift -/

variable {U : Window} {z : ℂ} {γ : Ray} {θ : ℝ}

theorem endTime_addIndex (V : Window) (γ : Ray) (j : ℤ) (n : ℕ) :
    Ray.endTime V (γ.addIndex j) n = Ray.endTime V γ n := rfl

theorem live_addIndex (V : Window) (γ : Ray) (j : ℤ) (t : ℝ) :
    Ray.live V (γ.addIndex j) t ↔ Ray.live V γ t := Iff.rfl

theorem logPath_addIndex (V : Window) (γ : Ray) (j : ℤ) :
    Ray.logPath V (γ.addIndex j) = deck j ∘ Ray.logPath V γ :=
  funext fun t => N29_1.tipLog_addIndex (e := Ray.atClock V γ t) j t

theorem ray_I (j : ℤ) : (Passage.ray U z (γ.addIndex j) k θ).I = (Passage.ray U z γ k θ).I := rfl

theorem deck_zero_comp (v : ℝ → ℂ) : deck 0 ∘ v = v := N29_7Fin.deck_zero_fun v

theorem ray_pos (j : ℤ) : (Passage.ray U z (γ.addIndex j) k θ).pos = (Passage.ray U z γ k θ).pos := by
  funext t
  show Complex.exp (deck 0 (Ray.logPath (around U z) (γ.addIndex j) t)) + z =
    Complex.exp (deck 0 (Ray.logPath (around U z) γ t)) + z
  rw [logPath_addIndex, N29_1.exp_deck, N29_1.exp_deck]
  exact congrArg (· + z) (N29_1.exp_deck j _)

theorem ray_arg (j : ℤ) (s t : ℝ) : (Passage.ray U z (γ.addIndex j) k θ).arg s t =
    (Passage.ray U z γ k θ).arg s t + j * fullTurn := by
  show logSecants _ (deck 0 ∘ Ray.logPath (around U z) (γ.addIndex j)) s t +
      expTurn (deck 0 (Ray.logPath (around U z) (γ.addIndex j) s))
        (deck 0 (Ray.logPath (around U z) (γ.addIndex j) t)) =
    logSecants _ (deck 0 ∘ Ray.logPath (around U z) γ) s t +
      expTurn (deck 0 (Ray.logPath (around U z) γ s)) (deck 0 (Ray.logPath (around U z) γ t)) +
        j * fullTurn
  rw [deck_zero_comp, deck_zero_comp, logPath_addIndex, N29_7Fin.logSecants_deck]
  have h : ∀ v, deck 0 v = v := fun v => N29_7Fin.deck_zero' v
  rw [h, h, h, h, Function.comp_apply, Function.comp_apply, N29_1.expTurn_deck]
  have hI : {t | Ray.live (around U z) (γ.addIndex j) t} = {t | Ray.live (around U z) γ t} := rfl
  rw [hI]
  unfold fullTurn
  ring

theorem ray_offset (j : ℤ) :
    (Passage.ray U z (γ.addIndex j) k θ).offset = (Passage.ray U z γ k θ).offset := rfl

/-- **A ray matched with its own shift is not shifted.** -/
theorem index_eq_zero (hk : chi k ≠ 0) (h : Fine (around U z) γ) {j : ℤ}
    (hj : Fine (around U z) (γ.addIndex j)) (hs : s ∈ (Passage.ray U z γ k θ).I)
    (hm : (Passage.ray U z γ k θ).matchedIn (Passage.ray U z (γ.addIndex j) k θ) k s s) : j = 0 := by
  set a := Passage.ray U z γ k θ with ha
  set b := Passage.ray U z (γ.addIndex j) k θ with hb
  have pa : IsPath a := h.isPath
  have pb : IsPath b := hj.isPath
  obtain ⟨u, hu, σ, hσ, hT⟩ := (matchedIn_iff pa pb hs hs).1 hm
  obtain ⟨d, hd, hI, hc, hi, -⟩ := pa.arc s hs
  -- near `s` the change of clock is the identity
  have hcont : ContinuousWithinAt σ (Icc u s) s := hT.cont s ⟨hu.le, le_rfl⟩
  have hev : ∀ᶠ r in 𝓝[<] s, σ r = r := by
    have h1 : 𝓝[<] s ≤ 𝓝[Icc u s] s := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hu]; exact nhdsWithin_mono _ Ico_subset_Icc_self
    have h2 : ∀ᶠ r in 𝓝[<] s, σ r ∈ Icc (s - d) (s + d) :=
      (hcont.mono_left h1).eventually (by rw [hσ]; exact Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [h2, Ioo_mem_nhdsLT (show max u (s - d) < s from max_lt hu (by linarith))]
      with r h3 h4
    have h5 := hT.pos r ⟨(le_max_left _ _).trans h4.1.le, h4.2.le⟩
    rw [hb, ray_pos, ← ha] at h5
    exact hi h3 ⟨(le_max_right _ _).trans h4.1.le, by linarith [h4.2]⟩ h5
  have hh := hT.hgt s ⟨hu.le, le_rfl⟩
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 hh
  obtain ⟨l, hl, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  set m := max (max u l) (s - ε / 2) with hmd
  have hms : m < s := max_lt (max_lt hu hl) (by linarith)
  have m1 : u ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : l ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : s - ε / 2 ≤ m := le_max_right _ _
  have key := h1 (y := ((2 * m + s) / 3, (m + 2 * s) / 3)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    constructor <;> constructor <;> dsimp only <;> linarith) ⟨by dsimp only; linarith, by dsimp only; linarith⟩
    ⟨by dsimp only; linarith, by dsimp only; linarith⟩ (by dsimp only; linarith)
  have e1 : σ ((2 * m + s) / 3) = (2 * m + s) / 3 := h2 ⟨by linarith, by linarith⟩
  have e2 : σ ((m + 2 * s) / 3) = (m + 2 * s) / 3 := h2 ⟨by linarith, by linarith⟩
  dsimp only at key
  rw [e1, e2] at key
  unfold hgt at key
  rw [hb, ray_offset, ray_arg, ← ha] at key
  have h3 : chi k * (j * fullTurn) = 0 := by linarith
  have h4 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  rcases mul_eq_zero.1 h3 with h5 | h5
  · exact absurd h5 hk
  · rcases mul_eq_zero.1 h5 with h6 | h6
    · exact_mod_cast h6
    · exact absurd h6 h4.ne'

/-- **Two rays on one path have the same lift**, if both have short helpers. -/
theorem index_eq_zero_of_help (hk : chi k ≠ 0) (h : Fine (around U z) γ) {j : ℤ}
    (hj : Fine (around U z) (γ.addIndex j)) {c c' : ℕ → Passage} (wp : ∀ i, IsPath (c i))
    (wp' : ∀ j, IsPath (c' j))
    (wf : ∀ i j T s t, (c i).firstAt (c' j) T s t → (c i).rule (c' j) k s t)
    (ha : ∀ α β, Help (Passage.ray U z γ k θ) c k α β)
    (hb : ∀ α β, Help (Passage.ray U z (γ.addIndex j) k θ) c' k α β) : j = 0 := by
  have h0 : Ray.endTime (around U z) γ 0 ∈ Alive (around U z) γ := endTime_alive 0
  obtain ⟨r, v, h1, h2, h3, hf⟩ := h.exists_fresh (p := .flow k 0 0) (θ := θ) (j := 0) h0
    (show Ray.endTime (around U z) γ 0 - 1 < _ by linarith)
  set m := (r + v) / 2 with hm
  have hmI : m ∈ Icc r v := ⟨by linarith, by linarith⟩
  have hfm : (Passage.ray U z γ k θ).fresh m := hf.2.2 m hmI
  have hfm' : (Passage.ray U z (γ.addIndex j) k θ).fresh m := by
    refine ⟨hj.isPath.arc m (hf.2.1 hmI), hfm.2.1, ?_⟩
    rw [ray_pos]; exact hfm.2.2
  have pa : IsPath (Passage.ray U z γ k θ) := h.isPath
  have pb : IsPath (Passage.ray U z (γ.addIndex j) k θ) := hj.isPath
  have hmem : m ∈ (Passage.ray U z γ k θ).I := hf.2.1 hmI
  refine index_eq_zero (θ := θ) hk h hj hmem ?_
  refine matched_in wp wp' wf (ha (m - 1) (m + 1)) (hb (m - 1) (m + 1)) (by linarith)
    (by linarith) (by linarith) (by linarith) hk pa pb hfm hfm' ?_
  refine ⟨r, hf.2.1 ⟨le_rfl, by linarith⟩, r, hf.2.1 ⟨le_rfl, by linarith⟩, by linarith, by linarith, ?_⟩
  unfold Passage.piece
  rw [ray_pos]

end IGBlueprint.Lib.N43_1Fin
