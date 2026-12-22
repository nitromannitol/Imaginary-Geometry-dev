import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinRuleB
import IGBlueprint.Lib.N25_1FinCut

/-!
# Node 27.3, piece K8: two rays with the same stopped ray

If two fine rays in two windows have the same ray stopped at the exit from `W`, then their passages agree up
to this exit, with positions, secants and offsets (`agree_of_stop`). First contacts, fresh contacts, the
rule and the matches at times before the exit pass from one pair to the other (`Agree`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3K8

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_1Fin
open IGBlueprint.Lib.N25_6Fin (Alive)

/-! ### Passages which agree up to a time -/

/-- Two passages which agree up to the time `τ`. -/
structure Agree (a b : Passage) (τ : ℝ) : Prop where
  pa : IsPath a
  pb : IsPath b
  lowa : ∀ t ∈ a.I, Iic t ⊆ a.I
  lowb : ∀ t ∈ b.I, Iic t ⊆ b.I
  ha : τ ∈ a.I
  hb : τ ∈ b.I
  pos : ∀ t ≤ τ, a.pos t = b.pos t
  arg : ∀ s t, s < t → t ≤ τ → a.arg s t = b.arg s t
  off : a.offset = b.offset

namespace Agree

variable {a b c d : Passage} {τ τ' s t T k : ℝ}

theorem symm (h : Agree a b τ) : Agree b a τ :=
  ⟨h.pb, h.pa, h.lowb, h.lowa, h.hb, h.ha, fun t ht => (h.pos t ht).symm, fun s t hs ht =>
    (h.arg s t hs ht).symm, h.off.symm⟩

theorem push (h : Agree a b τ) (hs : s < τ) : Push a b s s := by
  have hI : ∀ r ∈ Icc (s - (τ - s)) (s + (τ - s)), r ≤ τ := fun r hr => by linarith [hr.2]
  exact ⟨h.off, τ - s, sub_pos.2 hs, id, rfl, fun r hr => h.lowa τ h.ha (hI r hr),
    fun r hr => h.lowb τ h.hb (hI r hr), continuousOn_id, strictMonoOn_id,
    fun r hr => (h.pos r (hI r hr)).symm, fun r _ w hw hrw => h.arg r w hrw (hI w hw)⟩

theorem twin (h : Agree a b τ) (hs : s < τ) : Twin a b s s :=
  ⟨h.push hs, h.symm.push hs, h.pa, h.pb, h.lowa τ h.ha hs.le, h.lowb τ h.hb hs.le⟩

theorem image (h : Agree a b τ) {A : Set ℝ} (hA : A ⊆ Iic τ) : a.pos '' A = b.pos '' A :=
  image_congr fun t ht => h.pos t (hA ht)

theorem cut (h : Agree a b τ) (hT : T ≤ τ) : a.I ∩ Iic T = Iic T ∧ b.I ∩ Iic T = Iic T :=
  ⟨inter_eq_right.2 ((Iic_subset_Iic.2 hT).trans (h.lowa τ h.ha)),
    inter_eq_right.2 ((Iic_subset_Iic.2 hT).trans (h.lowb τ h.hb))⟩

theorem isolated (h : Agree a b τ) (hT : T ≤ τ) (hs : a.isolatedIn (a.I ∩ Iic T) s) :
    b.isolatedIn (b.I ∩ Iic T) s := by
  rw [(h.cut hT).1] at hs
  rw [(h.cut hT).2]
  obtain ⟨-, h2, h3⟩ := hs
  have hsτ : s ≤ τ := le_trans h2 hT
  refine ⟨h.pb.arc s (h.lowb τ h.hb hsτ), h2, fun N hN => ?_⟩
  rw [← h.pos s hsτ, ← h.image (sdiff_subset.trans (Iic_subset_Iic.2 hT))]
  exact h3 N hN

theorem fresh (h : Agree a b τ) (ht : t ≤ τ) (hs : a.fresh t) : b.fresh t := h.isolated ht hs

theorem firstAt (h : Agree a b τ) (h' : Agree c d τ') (hT : T ≤ τ) (ht : t ≤ τ')
    (hf : a.firstAt c T s t) : b.firstAt d T s t := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := hf
  refine ⟨h.lowb τ h.hb hT, h2, h.isolated hT h3, h'.fresh ht h4, ?_, ?_⟩
  · rw [← h.pos s (h2.le.trans hT), ← h'.pos t ht]; exact h5
  · have e1 : c.I ∩ Iio t = d.I ∩ Iio t := by
      rw [inter_eq_right.2 (Iio_subset_Iic_self.trans ((Iic_subset_Iic.2 ht).trans (h'.lowa τ' h'.ha))),
        inter_eq_right.2 (Iio_subset_Iic_self.trans ((Iic_subset_Iic.2 ht).trans (h'.lowb τ' h'.hb)))]
    rw [(h.cut hT).1, h.image (Iic_subset_Iic.2 hT), e1, h'.image (inter_subset_right.trans
      (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 ht)))] at h6
    rw [(h.cut hT).2]; exact h6

theorem freshAt (h : Agree a b τ) (h' : Agree c d τ') (hs : s ≤ τ) (ht : t ≤ τ')
    (hf : a.freshAt c s t) : b.freshAt d s t :=
  ⟨h.fresh hs hf.1, h'.fresh ht hf.2.1, by rw [← h.pos s hs, ← h'.pos t ht]; exact hf.2.2⟩

end Agree

/-! ### Secants of equal log paths -/

theorem secants_eq {I I' : Set ℝ} {v v' : ℝ → ℂ} (h : LogArc I v) (h' : LogArc I' v') {τ : ℝ} (hτ : τ ∈ I)
    (hτ' : τ ∈ I') (he : ∀ t ≤ τ, v t = v' t) {s t : ℝ} (hst : s < t) (ht : t ≤ τ) :
    logSecants I v s t = logSecants I' v' s t := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.spec
  obtain ⟨⟨h1', h2'⟩, h3'⟩ := h'.spec
  have hsub : secantDomain (Iic τ) ⊆ secantDomain I := fun p hp =>
    ⟨h.low τ hτ hp.1, h.low τ hτ hp.2.1, hp.2.2⟩
  have hsub' : secantDomain (Iic τ) ⊆ secantDomain I' := fun p hp =>
    ⟨h'.low τ hτ' hp.1, h'.low τ hτ' hp.2.1, hp.2.2⟩
  have hc : IsPreconnected (secantDomain (Iic τ)) := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ⟨?_, ?_, ?_⟩
    · exact convex_Iic τ hx.1 hy.1 ha hb hab
    · exact convex_Iic τ hx.2.1 hy.2.1 ha hb hab
    · have h4 := hx.2.2
      have h5 := hy.2.2
      show a * x.1 + b * y.1 < a * x.2 + b * y.2
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab; subst hab; simpa using h5
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h4 ha) (mul_le_mul_of_nonneg_left h5.le hb)
  obtain ⟨r, hr, hr', hrτ⟩ := ((h3 τ hτ).and ((h3' τ hτ').and (Iio_mem_atBot τ))).exists
  refine lift_unique hc (h1.mono hsub) (h1'.mono hsub') (w := fun p => v p.2 - v p.1)
    (fun p hp => h2 p (hsub hp)) (fun p hp => ?_) (x₀ := (r, τ)) ⟨le_of_lt hrτ, le_refl τ, hrτ⟩ ?_
    (s, t) ⟨hst.le.trans ht, ht, hst⟩
  · rw [he _ hp.1, he _ hp.2.1]; exact h2' p (hsub' hp)
  · show logSecants I v r τ = logSecants I' v' r τ
    rw [hr, hr', he _ le_rfl, he _ (le_of_lt hrτ)]

/-! ### The stopped ray decides the passage -/

/-- Before the exit from `W` the clock of the ray reads the stopped ray. -/
theorem clock_stop {p : Seed} {V W : Window} {g : Ray} (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W)
    (hW : insideCompactly W V) {t : ℝ} (ht : t ≤ (Ray.stop V W g).exitTime W) :
    Ray.atClock V g t = (Ray.stop V W g).absolute t := by
  have hl := h.live_of_le h0 hW ht
  obtain ⟨n, hn1, hn2, -, -⟩ := h.level h0 hW (sInf {n | t ≤ Ray.endTime V g n})
  rw [h.stop_absolute h0 hW ht hn2]
  exact h.level_absolute hn1 (Nat.sInf_mem hl)

theorem logPath_stop {p : Seed} {V W : Window} {g : Ray} (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W)
    (hW : insideCompactly W V) {t : ℝ} (ht : t ≤ (Ray.stop V W g).exitTime W) :
    Ray.logPath V g t = ((Ray.stop V W g).absolute t).tipLog t := by
  unfold Ray.logPath; rw [clock_stop h h0 hW ht]

/-- **Two rays with the same stopped ray have the same passage up to the exit.** -/
theorem agree_of_stop {p : Seed} {U U' W : Window} {z : ℂ} {g g' : Ray} (h : Rg p (around U z) g)
    (h' : Rg p (around U' z) g') (hf : Fine (around U z) g) (hf' : Fine (around U' z) g')
    (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W (around U z)) (hW' : insideCompactly W (around U' z))
    (he : Ray.stop (around U' z) W g' = Ray.stop (around U z) W g) (k θ : ℝ) :
    Agree (Passage.ray U z g k θ) (Passage.ray U' z g' k θ) ((Ray.stop (around U z) W g).exitTime W) := by
  set τ := (Ray.stop (around U z) W g).exitTime W with hτ
  have hτ' : (Ray.stop (around U' z) W g').exitTime W = τ := by rw [he]
  have hp : ∀ t ≤ τ, Ray.logPath (around U z) g t = Ray.logPath (around U' z) g' t := fun t ht => by
    rw [logPath_stop h h0 hW ht, logPath_stop h' h0 hW' (ht.trans_eq hτ'.symm), he]
  have hl : τ ∈ Alive (around U z) g := h.live_of_le h0 hW le_rfl
  have hl' : τ ∈ Alive (around U' z) g' := h'.live_of_le h0 hW' hτ'.ge
  have hd : ∀ t ≤ τ, (deck 0 ∘ Ray.logPath (around U z) g) t = (deck 0 ∘ Ray.logPath (around U' z) g') t :=
    fun t ht => congrArg (deck 0) (hp t ht)
  refine ⟨hf.isPath, hf'.isPath, fun t ht => low_alive ht, fun t ht => low_alive ht, hl, hl', fun t ht => ?_,
    fun s t hst ht => ?_, rfl⟩
  · exact congrArg (fun w => Complex.exp w + z) (hd t ht)
  · show logSecants (Alive (around U z) g) (deck 0 ∘ Ray.logPath (around U z) g) s t +
        expTurn ((deck 0 ∘ Ray.logPath (around U z) g) s) ((deck 0 ∘ Ray.logPath (around U z) g) t) =
      logSecants (Alive (around U' z) g') (deck 0 ∘ Ray.logPath (around U' z) g') s t +
        expTurn ((deck 0 ∘ Ray.logPath (around U' z) g') s) ((deck 0 ∘ Ray.logPath (around U' z) g') t)
    rw [secants_eq (hf.logArc 0) (hf'.logArc 0) hl hl' hd hst ht, hd s (hst.le.trans ht), hd t ht]

/-! ### Every live time is seen -/

/-- A live time comes before the exit from one of the windows `W`. -/
theorem exists_window {p : Seed} {U : Window} {z : ℂ} {g : Ray} (h : Rg p (around U z) g)
    (hf : Fine (around U z) g) {W : ℕ → Window} (hW : Wins U z W) {t : ℝ} (ht : t ∈ Alive (around U z) g) :
    ∃ k, t < (Ray.stop (around U z) (W k) g).exitTime (W k) := by
  obtain ⟨c, hc⟩ := ht
  refine (h.trace_sub_iff hW (fun k => ⟨hW.cpt k, fun w hw => mem_around.2 (hW.sub k w hw)⟩) hc).1 ?_
  rintro _ ⟨w, (rfl | ⟨s, hs, rfl⟩), rfl⟩
  · exact hW.sub 0 0 (subset_closure (hW.zero 0))
  · exact mem_around.1 (hf.walks.inside c s (le_trans hs hc))

end IGBlueprint.Lib.N27_3K8
