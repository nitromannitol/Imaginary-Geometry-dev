import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N47_3FinTrk
import IGBlueprint.Lib.N47_3FinTrn
import IGBlueprint.Lib.N47_3FinGrm

/-!
# Node 47.4, `InStep`: a line stage is covered by the extreme walk

`line_cover`: if a line stage of a walk starts at a point of the extreme walk of its side, then the extreme walk contains the stage: the readings
ahead are at most `-2` for the angle of the stage, so also for the extreme angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N59_1Fin (Along Near realAt realAt_of re_cont)

variable {k : ℝ} {C : Set Sample} {b : Steps} {i : BoundaryTurn} {r : ℝ} {S S' A B : Curve} {τ τ' θ' : ℝ} {F : SphereMap} {q : Curve} {w : Word}
  {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {s σ : Side} {ξ : ℝ → ℝ} {y : ℝ} {g : HField}

theorem ahead_ne (σ : Side) (y : ℝ) : (𝓝[{x : ℝ | 0 < σ.sign * (x - y)}] y).NeBot := by
  cases σ
  · have : {x : ℝ | 0 < Side.left.sign * (x - y)} = Iio y := by
      ext x; simp only [Side.sign, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith
    rw [this]; infer_instance
  · have : {x : ℝ | 0 < Side.right.sign * (x - y)} = Ioi y := by
      ext x; simp only [Side.sign, mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith
    rw [this]; infer_instance

theorem reading_mono (hk : flowing k) {θ₁ θ₂ : ℝ} (h : σ.sign * θ₁ ≤ σ.sign * θ₂) (x : ℝ) : b.reading k θ₁ σ x ≤ b.reading k θ₂ σ x := by
  have h1 : 0 < chi k := N47_3Fin.chi_pos' hk
  have h2 : 0 < lam k := N42_1Fin.lam_pos hk.1
  unfold Steps.reading
  have h3 : σ.sign * (b.value x + θ₁ * chi k) ≤ σ.sign * (b.value x + θ₂ * chi k) := by
    have := mul_le_mul_of_nonneg_right h h1.le
    linarith
  have := div_le_div_of_nonneg_right h3 h2.le
  linarith

theorem line_end (x y : ℝ) : (linePiece x y).finish = realPt y := by
  obtain ⟨p, hp, hpu⟩ := N43_3Fin.line_eq x y
  rw [hp, N4_3Rep.finish_ofRaw, hpu]; simp

theorem line_cover (hL : Along k b i r S A τ τ' F q w l f θ s ξ) (hB : TrackOn C k θ' b g r S' B 0) (hB0 : B.run 0 ∈ half)
    (hθ : σ.sign * θ' ≤ σ.sign * i.θ) (h0 : A.run τ ∈ B.trace) (hy : A.run τ = realPt y) (hσ : 0 < σ.sign * (y - r)) {t : ℝ} (ht : t ∈ Icc τ τ') :
    A.run t ∈ B.trace := by
  have h01 := hL.lin.lt_end
  have hle := hL.lin.le_one
  have hEc : IsClosed {t | A.run t ∈ B.trace} := (N9_8.isClosed_trace B).preimage (N17_2Window.continuous_run A)
  refine IsClosed.Icc_subset_of_forall_exists_gt (s := {t | A.run t ∈ B.trace}) (hEc.inter isClosed_Icc) h0 (fun t ht z hz => ?_) ht
  obtain ⟨htB, htI⟩ := ht
  have ht1 : t < 1 := htI.2.trans_le hle
  obtain ⟨y₁, hy₁, hσ₁⟩ : ∃ y₁, A.run t = realPt y₁ ∧ 0 < σ.sign * (y₁ - r) := by
    rcases htI.1.eq_or_lt with e | e
    · exact ⟨y, e ▸ hy, hσ⟩
    · obtain ⟨rfl, -⟩ := hL.from_ ⟨le_rfl, h01⟩ hy hσ
      obtain ⟨y₁, h1, h2, -⟩ := hL.real ⟨e, htI.2.le⟩ ht1
      exact ⟨y₁, h1, h2⟩
  obtain ⟨hN, -⟩ := hL.go htI hy₁ hσ₁
  obtain ⟨u, hu, hu'⟩ := htB
  have hu0 : u ≠ 0 := fun e => by
    rw [e, hy₁] at hu'
    exact N7_3Fin.realPt_not_half y₁ (hu' ▸ hB0)
  have hu1 : u ≠ 1 := fun e => by
    have h1 : B.run 1 = pole := hB.finish
    rw [e, h1, hy₁] at hu'; exact OnePoint.coe_ne_infty _ hu'.symm
  have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
  rcases hB.go u huI y₁ (hu'.trans hy₁) σ hσ₁ with ⟨-, y', hy', hgo⟩ | ⟨h1, -⟩
  · obtain ⟨-, hfrom⟩ := hL.from_ htI hy₁ hσ₁
    have hre := (re_cont A hy₁).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    have h2 : ∀ᶠ x in 𝓝[>] t, 0 < σ.sign * (y' - (value (A.run x)).re) :=
      ((hre.const_sub y').const_mul σ.sign).eventually (lt_mem_nhds hy')
    have h3 : ∀ᶠ x in 𝓝[>] t, x ∈ Ioo t (min z τ') := Ioo_mem_nhdsGT (lt_min hz htI.2)
    obtain ⟨x, h4, h5⟩ := (h2.and h3).exists
    have h6 : x < τ' := h5.2.trans_le (min_le_right _ _)
    obtain ⟨x', h7, h8⟩ := hfrom x ⟨h5.1, h6.le⟩ (h6.trans_le hle)
    rw [h7] at h4
    obtain ⟨p, hp, h9⟩ := hgo x' (by rw [mul_sub]; linarith) h4.le
    refine ⟨x, ?_, h5.1, h5.2.le.trans (min_le_left _ _)⟩
    show A.run x ∈ B.trace
    have h10 : B.run p = realPt x' := by rw [← run_part_one B u p, h9]; exact line_end _ _
    rw [h7, ← h10]
    exact ⟨p, ⟨hu.1.trans hp.1.le, hp.2⟩, rfl⟩
  · exfalso
    have := ahead_ne σ y₁
    obtain ⟨x, h2, h3⟩ := (hN.and h1).exists
    have h4 := reading_mono (b := b) hL.hk hθ x
    linarith

variable {v : BoundaryPlan} {c : Outward} {ω : HField} {j n N : ℕ} {W : Set Sph} {p : ℝ}

/-- The extreme walk of the side `s` from the tip. -/
abbrev ext (s : Side) : BoundaryPlan := [foreverTurn s.θ s]

/-- **A line stage which starts on the extreme walk of its side stays on it.** -/
theorem stage_cover (hP : Prg k C b r v c ω) (hh : Prg k C b r (hat v j i) c ω) (hj : v[j]? = some i) (ha : |i.θ| ≤ π / 2)
    (hE : Run k C b r (ext s) c ω N 0 (foreverTurn s.θ s))
    (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) (hT : c.state.past.finish ∈ half)
    (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = j) (hr : ¬ (runOf k v c n).state.runs k i.θ)
    (hp : p ∈ s.ray) (hfin : (runOf k v c n).state.past.finish = realPt p) (hpE : realPt p ∈ (runOf k (ext s) c N).state.past.trace)
    {x : ℝ} (hx : x ∈ (wside (runOf k v c n) k i).ray)
    (hx' : ∀ z ∈ ((runOf k v c n).state.turn k i.θ).sites (wside (runOf k v c n) k i), z ∈ (wside (runOf k v c n) k i).ray →
      (wside (runOf k v c n) k i).sign * x ≤ (wside (runOf k v c n) k i).sign * z) :
    (runOf k v c n).state.chart (realPt x) ∈ (runOf k v c n).state.past.trace ∪ (runOf k (ext s) c N).state.past.trace := by
  have hk := hP.hk
  have hjl : j < v.length := (List.getElem?_eq_some_iff.1 hj).1
  have hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π := hP.ang
  obtain ⟨M, H⟩ := hh.hat_run hjl.le
  have hsame : runOf k (hat v j i) c n = runOf k v c n := hat_eq hj n hidx.le
  have hnM : n < M := by
    by_contra hc
    have h1 : runOf k (hat v j i) c n = runOf k (hat v j i) c M := atStage_ended (not_lt.1 hc) (Or.inl H.done)
    rw [← hsame, h1, H.done] at hd; exact Bool.noConfusion hd
  rw [← hsame] at hd hidx hr hfin hx hx' ⊢
  set y := runOf k (hat v j i) c n with hy
  obtain ⟨τ, h0⟩ := H.prg.exists_time (r := r) hnM.le
  obtain ⟨τ', h1⟩ := H.prg.exists_time (r := r) (Nat.succ_le_of_lt hnM)
  obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
  obtain ⟨s', ξ, hL⟩ := H.walk_stage hd hidx hr hAt h0 h1
  -- the extreme walk
  have hE0 : Time k r (ext s) c N 0 0 := by
    obtain ⟨τ₀, h2⟩ := hE.prg.exists_time (r := r) (Nat.zero_le N)
    rwa [h2.first hE.prg hE.simple] at h2
  have hB := hE.track hbv hb hT (n₀ := 0) rfl hE0 (Nat.zero_le N) one_pos
  have hB0 : (way k r (ext s) c N).run 0 ∈ half := by
    show (way k r (ext s) c N).start ∈ half
    rw [(hE.prg.way_facts N).1]
    show translate (r : ℂ) (c.state.chart (pt 0)) ∈ half
    rw [hE.prg.fit.geo.tip]
    exact N5_2L.translate_half (Complex.ofReal_im _) hT
  -- the start of the stage
  have hpm : realPt p ∈ y.state.past.trace := hfin ▸ N7_3Fin.finish_mem _
  have hoff := (run_offV hk H.prg.ang H.prg.fit H.prg.path n).1 p (N42_1Fin.ray_ne hp) hpm
  obtain ⟨y', hy', h2⟩ := (hP.fit.geo.bd s p hp).resolve_left hoff
  have hAτ : (way k r (hat v j i) c M).run τ = realPt (y' + r) := by
    rw [h0.run H.prg]
    show emb r c y.state.past.finish = _
    rw [hfin]
    show translate (r : ℂ) (c.state.chart (realPt p)) = _
    rw [h2]
    show pt (y' + r) = pt _
    rw [Complex.ofReal_add]
  have hang : s.sign * (foreverTurn s.θ s).θ ≤ s.sign * (N47_3Fin.hold i).θ := by
    have h3 := abs_le.1 ha
    show s.sign * s.θ ≤ s.sign * i.θ
    cases s <;> simp only [Side.θ, Side.sign] <;> linarith [h3.1, h3.2]
  have hcov : ∀ t ∈ Icc τ τ', (way k r (hat v j i) c M).run t ∈ (way k r (ext s) c N).trace := fun t ht =>
    line_cover hL hB hB0 hang (by
      rw [h0.run H.prg, (hE.prg.way_facts N).2.2]
      show emb r c y.state.past.finish ∈ _
      rw [hfin]; exact mem_image_of_mem _ hpE) hAτ (σ := s) (by rw [add_sub_cancel_right]; exact hy') ht
  -- the point of the stage
  have hfit := ((H.prg.st n).live hd).1
  have hi : N47_3Fin.hold i ∈ hat v j i := H.mem
  have hcum := wside_dead (turnW_ordered hfit.ord _) (i := N47_3Fin.hold i) (fun h => hr ⟨hd, h⟩)
  have hstep : y.state.chart (realPt x) ∈ (runOf k (hat v j i) c (n + 1)).state.past.trace := by
    rw [Run.succ_eq, step_walk (H.not_ended hd hidx) (H.idx hidx) hr]
    rcases lt_or_eq_of_le (le_top : wtime y k (N47_3Fin.hold i) ≤ ⊤) with ht | ht
    · rw [walk_fin ht, (walk_fit hk H.prg.ang hfit hi hcum wend_nonneg fun x hx hx' => wend_free hx hx').2]
      refine Or.inr (mem_image_of_mem _ ?_)
      rw [linePiece_trace wend_nonneg]
      refine ⟨x, ⟨(show 0 < _ * x from hx).le, ?_⟩, rfl⟩
      have hs := wend_site ht (by
        have e1 : wtime y k (N47_3Fin.hold i) = Outward.lengthToVertex (y.state.turn k i.θ) (wside y k (N47_3Fin.hold i)) := min_eq_right le_top
        show ¬ (⊤ : ℝ≥0∞) ≤ _
        rw [not_le]; exact e1 ▸ ht)
      exact hx' _ hs.1 hs.2
    · have hfree : ∀ z ∈ (y.state.turn k i.θ).sites (wside y k (N47_3Fin.hold i)), z ∉ (wside y k (N47_3Fin.hold i)).ray := fun z hz hz' =>
        absurd (ht ▸ wtime_le (i := N47_3Fin.hold i) hz hz') (not_le.2 ENNReal.ofReal_lt_top)
      rw [walk_top ht, (walk_ray hk hfit hi hcum hfree).2.2]
      refine Or.inr (mem_image_of_mem _ ?_)
      rw [N7_3Fin.alongRay_trace]
      exact Or.inr ⟨x, (show 0 < _ * x from hx).le, rfl⟩
  have hseen := H.prg.inSeen (n + 1) hstep
  have h3 : emb r c (y.state.chart (realPt x)) ∈ (way k r (hat v j i) c M).run '' Icc 0 τ' := by
    rw [h1.image H.prg]; exact mem_image_of_mem _ hstep
  obtain ⟨t, ht, h4⟩ := h3
  rcases le_total t τ with h5 | h5
  · have h6 : emb r c (y.state.chart (realPt x)) ∈ emb r c '' y.state.past.trace := by
      rw [← h0.image H.prg]; exact ⟨t, ⟨ht.1, h5⟩, h4⟩
    obtain ⟨z, hz, h7⟩ := h6
    exact Or.inl (H.prg.emb_inj (H.prg.inSeen n hz) hseen h7 ▸ hz)
  · have h6 := hcov t ⟨h5, ht.2⟩
    rw [h4, (hE.prg.way_facts N).2.2] at h6
    obtain ⟨z, hz, h7⟩ := h6
    exact Or.inr (H.prg.emb_inj (hE.prg.inSeen N hz) hseen h7 ▸ hz)

end IGBlueprint.Lib.N47_4Fin
