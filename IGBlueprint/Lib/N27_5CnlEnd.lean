import IGBlueprint.Lib.N27_5CnlJoint

/-!
# Node 28.2: short helpers of a conical receiver

`At`: the conditions on the receiver at one list of rational data. `Ev`: some ray of the family joins the receiver
for these data. `ends`: the deterministic end of the proof. `conicalHelpers_of`: `ConicalHelpers k` from the short
helpers of 27.3, the reading of the heights and `ConicPathG k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Cnl

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N22_1Fin

/-- Rational data: five times, a level, and a disc. -/
structure Dat where
  r₀ : ℚ
  r : ℚ
  u : ℚ
  v : ℚ
  v₁ : ℚ
  n : ℕ
  q : ℚ × ℚ
  ρ : ℚ

def Dat.code (d : Dat) : (ℚ × ℚ × ℚ × ℚ × ℚ) × ℕ × (ℚ × ℚ) × ℚ :=
  ((d.r₀, d.r, d.u, d.v, d.v₁), d.n, d.q, d.ρ)

theorem Dat.code_inj : Function.Injective Dat.code := by
  rintro ⟨⟩ ⟨⟩ h; simp only [Dat.code, Prod.mk.injEq] at h; obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8; rfl

instance : Countable Dat := Dat.code_inj.countable

/-- The order of the rational times. -/
structure Dat.ok (d : Dat) : Prop where
  h1 : d.r₀ < d.r
  h2 : d.r < d.u
  h3 : d.u < d.v
  h4 : d.v < d.v₁

/-- **The conditions on the receiver.** The arc of `[r₀, v₁]` is fresh, marked and in a disc of `O`, and the
receiver is in the disc of the data at the time `r`. -/
structure At (O : Window) (mk : ℝ → Prop) (τ : ℕ → ℝ) (a : Passage) (d : Dat) : Prop where
  ok : d.ok
  fr : a.freshInterval d.r₀ d.v₁
  lvl : (d.v : ℝ) ≤ τ d.n
  mem : a.pos d.r ∈ ball (ratC d.q) d.ρ
  disc : ∃ (c : ℂ) (ρ : ℝ), ball c ρ ⊆ points O ∧ a.pos '' Icc (d.r₀ : ℝ) d.v₁ ⊆ ball c ρ
  mark : ∀ t ∈ Icc (d.r₀ : ℝ) d.v₁, mk t

/-- **A ray of the family joins the receiver.** -/
def Ev (V : Window) (l₀ : ℂ) (z : ℕ → ℂ) (d : Dat) (γ : Ray) (δ : ℕ → Ray) : Prop :=
  ∃ (i n : ℕ), (pathOf l₀ (γ d.n), pathOf (z i) (δ i n), endOf (exhauster (around V (z i)) n) (δ i n)) ∈
    hlpSet d.r₀ d.r d.u d.v (closedBall (ratC d.q) d.ρ)

/-- The passage of the helper `i`. -/
abbrev hp (V : Window) (z : ℕ → ℂ) (φ k : ℝ) (δ : ℕ → Ray) (i : ℕ) : Passage := Passage.ray V (z i) (δ i) k φ

/-- **A helper as a path gives the event.** -/
theorem ev_of_help {V U O : Window} {l₀ : ℂ} {z : ℕ → ℂ} {φ k θ : ℝ} {p : Seed} {m : ℤ} {mk : ℝ → Prop} {γ : Ray}
    {δ : ℕ → Ray} {d : Dat} (hγ : Fine (around U l₀) γ) (gγ : ∀ n, γ n ∈ Good)
    (hδ : ∀ i, Fine (around V (z i)) (δ i)) (gδ : ∀ i n, δ i n ∈ Good)
    (hA : At O mk (Ray.endTime (around U l₀) γ) (Passage.fromRay U l₀ γ p θ m) d)
    (hH : HelpP (Passage.fromRay U l₀ γ p θ m) (hp V z φ k δ) d.r₀ d.v₁) : Ev V l₀ z d γ δ := by
  obtain ⟨⟨o1, o2, o3, o4⟩, fr, lvl, mem, -, -⟩ := hA
  have o1' : (d.r₀ : ℝ) < d.r := by exact_mod_cast o1
  have o2' : (d.r : ℝ) < d.u := by exact_mod_cast o2
  have o3' : (d.u : ℝ) < d.v := by exact_mod_cast o3
  have o4' : (d.v : ℝ) < d.v₁ := by exact_mod_cast o4
  obtain ⟨i, s, hs, σ, h1, h2, h3, h4⟩ := hH d.r d.u d.v o1' o4' o2' o3'
    (fresh_sub fr o1'.le (o2'.trans o3') o4'.le) _ (isOpen_ball.mem_nhds mem)
  have hsv : s < d.v := hs.2.trans o3'
  have hσv : σ d.v ∈ (hp V z φ k δ i).I := h3.2.1 ⟨h3.1.le, le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, σ d.v ≤ Ray.endTime (around V (z i)) (δ i) n := hσv
  refine ⟨i, n, ?_⟩
  have e1 : endOf (exhauster (around V (z i)) n) (δ i n) = Ray.endTime (around V (z i)) (δ i) n := endOf_eq (gδ i n)
  have haI : Iic (d.v : ℝ) ⊆ (Passage.fromRay U l₀ γ p θ m).I :=
    fun t ht => (⟨d.n, le_trans ht lvl⟩ : Ray.live _ _ _)
  obtain ⟨σ', hσ'⟩ := hlp_of_foll (a := Passage.fromRay U l₀ γ p θ m) (c := hp V z φ k δ i) (r₀ := d.r₀)
    (f := pathOf l₀ (γ d.n)) (g := pathOf (z i) (δ i n)) (τ := Ray.endTime (around V (z i)) (δ i) n)
    (K := closedBall (ratC d.q) d.ρ) (ContinuousMap.continuous _) (ContinuousMap.continuous _)
    (fun t ht => pos_level hγ gγ (ht.trans lvl)) (fun t ht => pos_level (hδ i) (gδ i) ht) haI
    (fun t ht => (⟨n, ht⟩ : Ray.live _ _ _)) hs hsv h1 hn (h2.trans ball_subset_closedBall)
    (h3.2.2 _ ⟨le_rfl, h3.1.le⟩) h4
  exact ⟨(s, σ'), by show Hlp _ _ _ _ _ _ _ _ _ _; rw [e1]; exact hσ'⟩

/-- **The deterministic end.** -/
theorem ends {V U O : Window} {l : Sheet} {z : ℕ → ℂ} {φ k θ : ℝ} {p : Seed} {m : ℤ} {γ : Ray}
    {δ : ℕ → Ray} {Rd : HRel} {H : (B : Window) → Fld B} (R2 : Reads2 k Rd) (hl : l.over O)
    (hγ : Fine (around U l.z) γ) (gγ : ∀ n, γ n ∈ Good) (hδ : ∀ i, Fine (around V (z i)) (δ i))
    (gδ : ∀ i n, δ i n ∈ Good)
    (hA : RdsA Rd O H (fun t => l.marked U γ t m) (Passage.fromRay U l.z γ p θ m))
    (hB : ∀ i, RdsB Rd O V H (z i) (δ i) (hp V z φ k δ i))
    (hH : ∀ j, ∀ α β : ℝ, Help (hp V z φ k δ j) (hp V z φ k δ) k α β)
    (hE : ∀ d : Dat, At O (fun t => l.marked U γ t m) (Ray.endTime (around U l.z) γ)
      (Passage.fromRay U l.z γ p θ m) d → Ev V l.z z d γ δ) {r T : ℝ}
    (hfr : (Passage.fromRay U l.z γ p θ m).freshInterval r T)
    (hO : (Passage.fromRay U l.z γ p θ m).pos '' Icc r T ⊆ points O) (hmk : l.marked U γ r m) {N : Set ℂ}
    (hN : N ∈ 𝓝 ((Passage.fromRay U l.z γ p θ m).pos r)) :
    ∃ i, ∃ s ∈ Ioo r T, ∃ t ∈ (hp V z φ k δ i).I, (hp V z φ k δ i).fresh t ∧ (hp V z φ k δ i).earlier t ⊆ N ∧
      (hp V z φ k δ i).earlier t ∩ (Passage.fromRay U l.z γ p θ m).pos '' Icc r T ⊆
        {(Passage.fromRay U l.z γ p θ m).pos s} ∧
      (Passage.fromRay U l.z γ p θ m).matchedOut (hp V z φ k δ i) k s t := by
  set a := Passage.fromRay U l.z γ p θ m with ha
  have pa : IsPath a := hγ.isPath
  have hI : Icc r T ⊆ a.I := hfr.2.1
  have hrT : r < T := hfr.1
  have hc : ContinuousOn a.pos (Icc r T) := pa.cont.mono hI
  have hinj : InjOn a.pos (Icc r T) := injOn_fresh hfr
  have hr : r ∈ Icc r T := ⟨le_rfl, hrT.le⟩
  have hmkT : ∀ t ∈ Icc r T, l.marked U γ t m := fun t ht =>
    Fine.marked_persist (p := p) (θ := θ) hγ hl isPreconnected_Icc hI (fun x hx => hO ⟨x, hx, rfl⟩) hr ht hmk
  -- a disc around the start, and the time until which the arc stays in it
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 O.isOpen _ (hO ⟨r, hr, rfl⟩)
  have h1 : ∀ᶠ t in 𝓝[Icc r T] r, a.pos t ∈ interior N ∩ ball (a.pos r) ε :=
    (hc r hr).eventually ((isOpen_interior.inter isOpen_ball).mem_nhds ⟨mem_interior_iff_mem_nhds.2 hN, mem_ball_self hε⟩)
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨v₁, w1, w2⟩ := exists_rat_btwn (show r < min T (r + η) from lt_min hrT (by linarith))
  have w3 : (v₁ : ℝ) < T := w2.trans_le (min_le_left _ _)
  have h3 : ∀ t ∈ Icc r (v₁ : ℝ), a.pos t ∈ interior N ∩ ball (a.pos r) ε := fun t ht =>
    h2 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_right T (r + η)],
      ht.1, ht.2.trans w3.le⟩
  obtain ⟨v, v2, v3⟩ := exists_rat_btwn w1
  obtain ⟨u, u2, u3⟩ := exists_rat_btwn v2
  obtain ⟨r', r2, r3⟩ := exists_rat_btwn u2
  obtain ⟨r₀, r4, r5⟩ := exists_rat_btwn r2
  have hr'T : (r' : ℝ) ∈ Icc r T := ⟨r2.le, by linarith⟩
  -- the open set which contains the pasts of the helpers
  have c1 : IsClosed (a.pos '' Icc r (r₀ : ℝ)) :=
    (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc le_rfl (by linarith)))).isClosed
  have c2 : IsClosed (a.pos '' Icc (v : ℝ) T) :=
    (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc (by linarith) le_rfl))).isClosed
  set W : Set ℂ := interior N ∩ (a.pos '' Icc r (r₀ : ℝ))ᶜ ∩ (a.pos '' Icc (v : ℝ) T)ᶜ with hW
  have hWo : IsOpen W := (isOpen_interior.inter c1.isOpen_compl).inter c2.isOpen_compl
  have hrW : a.pos r' ∈ W := by
    refine ⟨⟨(h3 _ ⟨r2.le, by linarith⟩).1, ?_⟩, ?_⟩
    · rintro ⟨y, hy, he⟩
      have := hinj ⟨hy.1, by linarith [hy.2]⟩ hr'T he
      linarith [hy.2]
    · rintro ⟨y, hy, he⟩
      have := hinj ⟨by linarith [hy.1], hy.2⟩ hr'T he
      linarith [hy.1]
  obtain ⟨ε', hε', hεW⟩ := Metric.isOpen_iff.1 hWo _ hrW
  obtain ⟨q, ρ, q1, q2, q3⟩ := exists_ratball2 isOpen_ball (mem_ball_self (x := a.pos r') hε')
  have hK : closedBall (ratC q) ((ρ / 2 : ℚ) : ℝ) ⊆ W :=
    (closedBall_subset_ball (by push_cast; linarith)).trans (q2.trans hεW)
  obtain ⟨n, hn⟩ : ∃ n, (v : ℝ) ≤ Ray.endTime (around U l.z) γ n := hI ⟨by linarith, by linarith⟩
  let d : Dat := ⟨r₀, r', u, v, v₁, n, q, ρ / 2⟩
  have hd : At O (fun t => l.marked U γ t m) (Ray.endTime (around U l.z) γ) a d :=
    ⟨⟨by exact_mod_cast r5, by exact_mod_cast r3, by exact_mod_cast u3, by exact_mod_cast v3⟩,
      fresh_sub hfr r4.le (by show (r₀ : ℝ) < v₁; linarith) w3.le, hn, by
        show a.pos r' ∈ ball (ratC q) ((ρ / 2 : ℚ) : ℝ); push_cast; exact q3,
      ⟨a.pos r, ε, hεO, by
        rintro _ ⟨t, ht, rfl⟩; exact (h3 t ⟨r4.le.trans ht.1, ht.2⟩).2⟩,
      fun t ht => hmkT t ⟨r4.le.trans ht.1, le_trans ht.2 w3.le⟩⟩
  obtain ⟨i, n', ⟨s, σ⟩, hhl⟩ := hE d hd
  have hhl' : Hlp r₀ r' u v (closedBall (ratC q) ((ρ / 2 : ℚ) : ℝ)) (pathOf l.z (γ n)) (pathOf (z i) (δ i n'))
      (Ray.endTime (around V (z i)) (δ i) n') s σ := by
    have e1 : endOf (exhauster (around V (z i)) n') (δ i n') = Ray.endTime (around V (z i)) (δ i) n' := endOf_eq (gδ i n')
    have h4 : Hlp r₀ r' u v (closedBall (ratC q) ((ρ / 2 : ℚ) : ℝ)) (pathOf l.z (γ n)) (pathOf (z i) (δ i n'))
      (endOf (exhauster (around V (z i)) n') (δ i n')) s σ := hhl
    rwa [e1] at h4
  have pb : IsPath (hp V z φ k δ i) := (hδ i).isPath
  have hJ : Joins a (hp V z φ k δ i) (closedBall (ratC q) ((ρ / 2 : ℚ) : ℝ)) r₀ r' u v s σ :=
    joins_of_hlp (ContinuousMap.continuous _) (ContinuousMap.continuous _) σ.continuous
      (fun t ht => pos_level hγ gγ (ht.trans hn)) (fun t ht => pos_level (hδ i) (gδ i) ht)
      (fun t ht => (⟨n', ht⟩ : Ray.live _ _ _)) pb isClosed_closedBall (by linarith) u3 hhl'
  have hsv : s < (v : ℝ) := hJ.hi.trans u3
  have hsr : (r' : ℝ) < s := hJ.lo
  have hsub : Icc (r₀ : ℝ) v ⊆ Icc r T := Icc_subset_Icc r4.le (by linarith)
  have hsub' : Icc (r₀ : ℝ) v₁ ⊆ Icc r T := Icc_subset_Icc r4.le w3.le
  obtain ⟨j, t, t1, t2, t3, t4, t5⟩ := second (α := 0) (β := 0) pa pb (fun j => (hδ j).isPath) hJ hsv hK hWo r5 (hsub.trans hI)
    (fun v' hv' hfb => track_of_foll R2 pa hA (hδ i) (hB i) (α := r₀) (β := v₁) (by linarith) hv'.1 (by linarith [hv'.2])
      (hsub'.trans hI) ((image_mono hsub').trans hO) (fun t ht => hmkT t (hsub' ht)) (hJ.foll.sub le_rfl hv'.2.le)
      (fun t ht => hfr.2.2 t ⟨by linarith [ht.1], by linarith [ht.2, hv'.2]⟩) hfb) (hH i)
  refine ⟨j, s, ⟨by linarith, by linarith⟩, t, t1, t2, fun w hw => interior_subset (t3 hw).1.1, ?_, t5⟩
  rintro w ⟨hw, y, hy, rfl⟩
  have h5 := t3 hw
  rcases le_total y r₀ with h6 | h6
  · exact absurd ⟨y, ⟨hy.1, h6⟩, rfl⟩ h5.1.2
  · rcases le_total y v with h7 | h7
    · exact t4 ⟨hw, y, ⟨h6, h7⟩, rfl⟩
    · exact absurd ⟨y, ⟨h7, hy.2⟩, rfl⟩ h5.2

end IGBlueprint.Lib.N27_5Cnl
