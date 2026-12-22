import IGBlueprint.Lib.N27_5CnlMeas

/-!
# Node 28.2: reading "a helper follows the receiver" at rational times

`Joins`: a passage joins the arc of another one at a time in `(r, u)`, follows it until `v`, and was off this arc
before. `hlp_of_foll`: a helper gives the condition `Hlp` on the two paths. `joins_of_hlp`: the way back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Cnl

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin

/-- **The passage `c` joins the arc of `a` at `s` and follows it until `v`.** -/
structure Joins (a c : Passage) (K : Set ℂ) (r₀ r u v s : ℝ) (σ : ℝ → ℝ) : Prop where
  lo : r < s
  hi : s < u
  foll : Foll a c s v σ
  alive : σ v ∈ c.I
  near : c.earlier (σ s) ⊆ K
  fresh : c.fresh (σ s)
  off : ∀ x < σ s, ∀ y ∈ Icc r₀ v, c.pos x ≠ a.pos y

/-- The nearest time of `[s, v]`. -/
def clp (s v t : ℝ) : ℝ := max s (min t v)

theorem clp_mem {s v : ℝ} (h : s ≤ v) (t : ℝ) : clp s v t ∈ Icc s v :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clp_eq {s v t : ℝ} (h : t ∈ Icc s v) : clp s v t = t := by
  unfold clp; rw [min_eq_left h.2, max_eq_right h.1]

theorem continuous_clp (s v : ℝ) : Continuous (clp s v) := continuous_const.max (continuous_id.min continuous_const)

theorem clp_mono (s v : ℝ) : Monotone (clp s v) := fun _ _ h => max_le_max le_rfl (min_le_min_right _ h)

theorem clp_diff {s v p q : ℝ} (hsv : s ≤ v) (h : p ≤ q) : p - clp s v p ≤ q - clp s v q := by
  unfold clp
  rcases le_total p v with h1 | h1 <;> rcases le_total q v with h2 | h2 <;> simp only [min_eq_left h1, min_eq_left h2,
    min_eq_right h1, min_eq_right h2]
  · rcases le_total s p with h3 | h3 <;> rcases le_total s q with h4 | h4 <;> simp only [max_eq_left h3, max_eq_left h4,
      max_eq_right h3, max_eq_right h4] <;> linarith
  · rcases le_total s p with h3 | h3 <;> simp only [max_eq_left h3, max_eq_right h3, max_eq_right hsv] <;> linarith
  · have h5 : p = v := le_antisymm (h.trans h2) h1
    have h6 : q = v := le_antisymm h2 (h1.trans h)
    rw [h5, h6]
  · linarith

/-- A strictly increasing extension of the time change. -/
def ext (s v : ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ := σ (clp s v t) + (t - clp s v t)

theorem ext_eq {s v t : ℝ} {σ : ℝ → ℝ} (h : t ∈ Icc s v) : ext s v σ t = σ t := by
  unfold ext; rw [clp_eq h]; ring

theorem ext_strict {s v : ℝ} {σ : ℝ → ℝ} (hsv : s ≤ v) (h : StrictMonoOn σ (Icc s v)) : StrictMono (ext s v σ) := by
  intro p q hpq
  unfold ext
  have h1 := clp_diff hsv hpq.le
  rcases (clp_mono s v hpq.le).eq_or_lt with h2 | h2
  · rw [h2]; linarith
  · linarith [h (clp_mem hsv p) (clp_mem hsv q) h2]

theorem ext_cont {s v : ℝ} {σ : ℝ → ℝ} (hsv : s ≤ v) (h : ContinuousOn σ (Icc s v)) : Continuous (ext s v σ) :=
  (h.comp_continuous (continuous_clp s v) fun t => clp_mem hsv t).add (continuous_id.sub (continuous_clp s v))

theorem exists_nat_le {ε : ℝ} (h : 0 < ε) : ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt h
  exact ⟨m, hm.le⟩

variable {a c : Passage} {f g : ℝ → ℂ} {τ r₀ r u v s : ℝ} {σ : ℝ → ℝ} {K : Set ℂ}

/-- **A helper gives the condition on the paths.** -/
theorem hlp_of_foll (hfc : Continuous f) (hgc : Continuous g) (hf : ∀ t ≤ v, a.pos t = f t)
    (hg : ∀ t ≤ τ, c.pos t = g t) (haI : Iic v ⊆ a.I) (hcI : Iic τ ⊆ c.I) (hs : s ∈ Ioo r u) (hsv : s < v)
    (h : Foll a c s v σ) (hτ : σ v ≤ τ) (hK : c.earlier (σ s) ⊆ K) (hfr : c.fresh (σ s))
    (hd : Disjoint (c.pos '' (c.I ∩ Iio (σ s))) (a.earlier v)) :
    ∃ σ' : C(ℝ, ℝ), Hlp r₀ r u v K f g τ s σ' := by
  have es : ext s v σ s = σ s := ext_eq ⟨le_rfl, hsv.le⟩
  have ev : ext s v σ v = σ v := ext_eq ⟨hsv.le, le_rfl⟩
  have hsτ : σ s ≤ τ := (h.mono ⟨le_rfl, hsv.le⟩ ⟨hsv.le, le_rfl⟩ hsv).le.trans hτ
  refine ⟨⟨ext s v σ, ext_cont hsv.le h.cont⟩, hs.1, hs.2, fun p q hpq => ext_strict hsv.le h.mono (by exact_mod_cast hpq),
    ?_, fun x h1 h2 => ?_, fun x hx => ?_, fun p q hq => ?_, fun q hq => ?_⟩
  · show ext s v σ v ≤ τ; rw [ev]; exact hτ
  · have hx : (x : ℝ) ∈ Icc s v := ⟨h1.le, h2.le⟩
    show g (ext s v σ x) = f x
    rw [ext_eq hx, ← hg _ ((h.mono.monotoneOn hx ⟨hsv.le, le_rfl⟩ h2.le).trans hτ), h.pos x hx, hf x h2.le]
  · have hx' : (x : ℝ) < σ s := es ▸ hx
    rw [← hg _ (hx'.le.trans hsτ)]
    exact hK (subset_closure ⟨x, ⟨hcI (hx'.le.trans hsτ), hx'.le⟩, rfl⟩)
  · have hq' : (q : ℝ) < σ s := es ▸ hq
    have hcont : ContinuousOn (fun y : ℝ × ℝ => dist (g y.1) (f y.2)) (Icc (p : ℝ) q ×ˢ Icc r₀ v) :=
      ((hgc.comp continuous_fst).dist (hfc.comp continuous_snd)).continuousOn
    obtain ⟨ε, hε, h1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hcont (a := 0) fun y hy => by
      refine dist_pos.2 fun he => ?_
      have k1 : y.1 < σ s := hy.1.2.trans_lt hq'
      refine Set.disjoint_left.1 hd ⟨y.1, ⟨hcI (k1.le.trans hsτ), k1⟩, rfl⟩ ?_
      rw [hg _ (k1.le.trans hsτ), he, ← hf _ hy.2.2]
      exact subset_closure ⟨y.2, ⟨haI hy.2.2, hy.2.2⟩, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_le hε
    refine ⟨m, fun x y h2 h3 h4 h5 => ?_⟩
    have k2 : (p : ℝ) ≤ x := by exact_mod_cast h2.le
    have k3 : (x : ℝ) ≤ q := by exact_mod_cast h3.le
    exact hm.trans (h1 (x, y) ⟨⟨k2, k3⟩, h4.le, h5.le⟩)
  · have hq' : (q : ℝ) < σ s := es ▸ hq
    have h0 : c.I ∩ Iic (q : ℝ) ⊆ (c.I ∩ Iic (σ s)) \ Ioi (q : ℝ) := fun y hy =>
      ⟨⟨hy.1, le_trans hy.2 hq'.le⟩, fun h3 => absurd (mem_Ioi.1 h3) (not_lt.2 (mem_Iic.1 hy.2))⟩
    have h1 : c.pos (σ s) ∉ c.earlier q := fun h2 => hfr.2.2 (Ioi (q : ℝ)) (Ioi_mem_nhds hq')
      (closure_mono (image_mono h0) h2)
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 isClosed_earlier.isOpen_compl _ h1
    obtain ⟨m, hm⟩ := exists_nat_le hε
    refine ⟨m, fun x hx => hm.trans ?_⟩
    have hx1 : (x : ℝ) ≤ q := by exact_mod_cast hx.le
    have hx' : (x : ℝ) < σ s := hx1.trans_lt hq'
    show ε ≤ dist (g x) (g (ext s v σ s))
    rw [es, ← hg _ hsτ, ← hg _ (hx'.le.trans hsτ)]
    by_contra h3
    exact h2 (mem_ball.2 (not_le.1 h3)) (subset_closure ⟨x, ⟨hcI (hx'.le.trans hsτ), hx1⟩, rfl⟩)

/-- A closed condition at the rational times before `t` holds at all times before `t`. -/
theorem closed_rat {T : Set ℝ} (hT : IsClosed T) {p q : ℝ} (h : ∀ x : ℚ, p < x → (x : ℝ) < q → (x : ℝ) ∈ T) (hpq : p < q) :
    Icc p q ⊆ T := by
  rw [← closure_Ioo hpq.ne]
  refine closure_minimal (fun y hy => ?_) hT
  have h1 : y ∈ closure (Ioo p q ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hy
  refine closure_minimal ?_ hT h1
  rintro _ ⟨hx, x, rfl⟩
  exact h x hx.1 hx.2

/-- **The way back.** -/
theorem joins_of_hlp (hfc : Continuous f) (hgc : Continuous g) (hσ : Continuous σ) (hf : ∀ t ≤ v, a.pos t = f t)
    (hg : ∀ t ≤ τ, c.pos t = g t) (hcI : Iic τ ⊆ c.I) (pc : IsPath c) (hK : IsClosed K) (hr₀ : r₀ < v) (huv : u < v)
    (h : Hlp r₀ r u v K f g τ s σ) : Joins a c K r₀ r u v s σ := by
  have hsv : s < v := h.hi.trans huv
  have hm : StrictMono σ := by
    have h1 : ∀ x y : ℝ, x < y → σ x ≤ σ y := fun x y hxy => by
      by_contra h2
      push Not at h2
      obtain ⟨δ, hδ, h3⟩ := Metric.continuous_iff.1 hσ x ((σ x - σ y) / 2) (by linarith)
      obtain ⟨δ', hδ', h4⟩ := Metric.continuous_iff.1 hσ y ((σ x - σ y) / 2) (by linarith)
      obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show x < min (x + δ) ((x + y) / 2) from lt_min (by linarith) (by linarith))
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show max (y - δ') ((x + y) / 2) < y from max_lt (by linarith) (by linarith))
      have k1 := h3 p (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (x + δ) ((x + y) / 2)])
      have k2 := h4 q (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left (y - δ') ((x + y) / 2)])
      rw [Real.dist_eq, abs_lt] at k1 k2
      have k3 := h.mono p q (by
        have : (p : ℝ) < q := by linarith [min_le_right (x + δ) ((x + y) / 2), le_max_right (y - δ') ((x + y) / 2)]
        exact_mod_cast this)
      linarith [k1.1, k2.2]
    intro x y hxy
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn hxy
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn p2
    exact (h1 x p p1).trans_lt ((h.mono p q (by exact_mod_cast q1)).trans_le (h1 q y q2))
  have hsτ : σ s ≤ τ := (hm hsv).le.trans h.life
  have hpos : ∀ t ∈ Icc s v, g (σ t) = f t :=
    closed_rat (isClosed_eq (hgc.comp hσ) hfc) (fun x h1 h2 => h.fol x h1 h2) hsv
  have hnear : ∀ t ≤ σ s, g t ∈ K := fun t ht =>
    closed_rat (hK.preimage hgc) (fun x _ h2 => h.near x h2) (show t - 1 < σ s by linarith) ⟨by linarith, ht⟩
  refine ⟨h.lo, h.hi, ⟨hσ.continuousOn, hm.strictMonoOn _, fun t ht => ?_⟩, hcI h.life, ?_, ?_, fun x hx y hy he => ?_⟩
  · rw [hg _ ((hm.monotone ht.2).trans h.life), hpos t ht, hf t ht.2]
  · refine closure_minimal ?_ hK
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    rw [hg t (le_trans ht hsτ)]; exact hnear t ht
  · refine ⟨pc.arc _ (hcI hsτ), ⟨hcI hsτ, mem_Iic.2 le_rfl⟩, fun N hN hc => ?_⟩
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show σ s - ε < σ s by linarith)
    obtain ⟨m, h2⟩ := h.fresh q q2
    have h3 : c.pos '' ((c.I ∩ Iic (σ s)) \ N) ⊆ {w | 1 / ((m : ℝ) + 1) ≤ dist w (g (σ s))} := by
      rintro _ ⟨t, ⟨⟨-, ht⟩, htN⟩, rfl⟩
      have ht' : t ≤ σ s := ht
      have h4 : t ≤ q := by
        by_contra h5
        push Not at h5
        exact htN (h1 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      show 1 / ((m : ℝ) + 1) ≤ dist (c.pos t) (g (σ s))
      rw [hg t (ht'.trans hsτ)]
      exact closed_rat (T := {y | 1 / ((m : ℝ) + 1) ≤ dist (g y) (g (σ s))})
        (isClosed_le continuous_const (hgc.dist continuous_const)) (fun x _ h2' => h2 x (by exact_mod_cast h2'))
        (show t - 1 < q by linarith) ⟨by linarith, h4⟩
    have h4 := closure_minimal h3 (isClosed_le continuous_const (continuous_id.dist continuous_const)) hc
    have h5 : 1 / ((m : ℝ) + 1) ≤ dist (c.pos (σ s)) (g (σ s)) := h4
    rw [hg _ hsτ, dist_self] at h5
    exact absurd h5 (not_le.2 (by positivity))
  · rw [hg x (hx.le.trans hsτ), hf y hy.2] at he
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn hx
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show x - 1 < x by linarith)
    obtain ⟨m, h1⟩ := h.off p q q2
    have h2 : ∀ x' : ℚ, (p : ℝ) < x' → (x' : ℝ) < q → ∀ y ∈ Icc r₀ v, 1 / ((m : ℝ) + 1) ≤ dist (g x') (f y) :=
      fun x' k1 k2 => closed_rat (T := {y | 1 / ((m : ℝ) + 1) ≤ dist (g x') (f y)})
        (isClosed_le continuous_const (continuous_const.dist hfc))
        (fun y' k3 k4 => h1 x' y' (by exact_mod_cast k1) (by exact_mod_cast k2) k3 k4) hr₀
    have h3 : 1 / ((m : ℝ) + 1) ≤ dist (g x) (f y) :=
      closed_rat (T := {x' | 1 / ((m : ℝ) + 1) ≤ dist (g x') (f y)})
        (isClosed_le continuous_const (hgc.dist continuous_const)) (fun x' k1 k2 => h2 x' k1 k2 y hy)
        (p2.trans q1) ⟨p2.le, q1.le⟩
    rw [he, dist_self] at h3
    exact absurd h3 (not_le.2 (by positivity))

end IGBlueprint.Lib.N27_5Cnl
