import IGBlueprint.Lib.N5_4MappedLanding
import IGBlueprint.Lib.N5_4CorridorField

/-! Countable compact exhaustion of direct first-landing arcs in the
normalized half-plane, with real contacts in the matched collars. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N5_4

/-- The planar open neighborhood of the upper half-plane and the
specified real collars. -/
def collarOpen (I : Set ℝ) : Set ℂ := H ∪ Complex.re ⁻¹' I

private theorem isOpen_collarOpen {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (collarOpen I) := N4_5.isOpen_QH.union (hI.preimage Complex.continuous_re)

/-- A compact member of the exhaustion inside the collar neighborhood. -/
def innerRecord (I : Set ℝ) (n : ℕ) : Set ℂ :=
  (closedBall 0 (n+1) ∩ {z | 1/((n:ℝ)+1) ≤ infDist z (collarOpen I)ᶜ}) ∩ QuantumZipper.Hbar

/-- The open observation with an extra buffer. -/
def observation (I : Set ℝ) (n : ℕ) : Window :=
  ⟨(ball 0 ((n:ℝ)+2) ∩ {z | 1/((n:ℝ)+2) < infDist z (collarOpen I)ᶜ}) ∩ H,
    (isOpen_ball.inter (isOpen_lt continuous_const (continuous_infDist_pt (collarOpen I)ᶜ))).inter N4_5.isOpen_QH⟩

theorem isCompact_innerRecord (I : Set ℝ) (n : ℕ) : IsCompact (innerRecord I n) :=
  ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt (collarOpen I)ᶜ))).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

theorem observation_contacts (I : Set ℝ) (n : ℕ) :
    (points (observation I n) ⊆ H) ∧ IsCompact (closure (points (observation I n))) ∧
      (∀ t : ℝ, (t : ℂ) ∈ closure (points (observation I n)) → t ∈ I) ∧
      innerRecord I n ∩ H ⊆ points (observation I n) := by
  refine ⟨inter_subset_right,?_,?_,?_⟩
  · refine (isCompact_closedBall (0:ℂ) ((n:ℝ)+2)).of_isClosed_subset isClosed_closure ?_
    exact closure_minimal ((inter_subset_left.trans inter_subset_left).trans ball_subset_closedBall) isClosed_closedBall
  · intro t ht
    have hd : 1/((n:ℝ)+2) ≤ infDist (t : ℂ) (collarOpen I)ᶜ :=
      closure_minimal (fun z hz => (show 1/((n:ℝ)+2) < infDist z (collarOpen I)ᶜ from hz.1.2).le) (isClosed_le continuous_const (continuous_infDist_pt (collarOpen I)ᶜ)) ht
    by_contra hn
    have hbad : (t : ℂ) ∈ (collarOpen I)ᶜ := by
      intro h
      rcases h with h | h
      · change 0 < (t : ℂ).im at h
        simp at h
      · exact hn (by simpa using h)
    rw [infDist_zero_of_mem hbad] at hd
    exact (one_div_pos.2 (by positivity : 0 < (n:ℝ)+2)).not_ge hd
  · intro z hz
    refine ⟨⟨?_,?_⟩,hz.2⟩
    · exact (closedBall_subset_ball (by push_cast; linarith : (n:ℝ)+1 < (n:ℝ)+2)) hz.1.1.1
    · exact (one_div_lt_one_div_of_lt (by positivity) (by linarith : (n:ℝ)+1 < (n:ℝ)+2)).trans_le hz.1.1.2

/-- A compact planar set contained in the upper half-plane with
specified real contacts is enclosed in one compact record. -/
theorem exists_innerRecord {I : Set ℝ} (hI : IsOpen I) (hIc : Iᶜ.Nonempty)
    {A : Set ℂ} (hA : IsCompact A) (hAn : A.Nonempty)
    (hAG : A ⊆ collarOpen I) (hAH : A ⊆ QuantumZipper.Hbar) :
    ∃ n, A ⊆ innerRecord I n := by
  have hbad : IsClosed (collarOpen I)ᶜ := (isOpen_collarOpen hI).isClosed_compl
  have hbadne : ((collarOpen I)ᶜ).Nonempty := by
    obtain ⟨t,ht⟩ := hIc
    refine ⟨(t : ℂ),?_⟩
    intro h
    rcases h with h | h
    · change 0 < (t : ℂ).im at h
      simp at h
    · exact ht (by simpa using h)
  obtain ⟨z,hz,hmin⟩ := hA.exists_isMinOn hAn ((continuous_infDist_pt (collarOpen I)ᶜ).continuousOn)
  have hp : 0 < infDist z (collarOpen I)ᶜ :=
    (hbad.notMem_iff_infDist_pos hbadne).1 (by simpa using hAG hz)
  obtain ⟨r,hr⟩ := hA.isBounded.subset_ball (0:ℂ)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt r
  obtain ⟨n₁,hn₁⟩ := exists_nat_one_div_lt hp
  let n := max n₀ n₁
  have hnr : r ≤ (n:ℝ)+1 := by
    have : (n₀:ℝ) ≤ (n:ℝ) := by exact_mod_cast le_max_left n₀ n₁
    linarith
  have hn₁' : (n₁:ℝ)+1 ≤ (n:ℝ)+1 := by
    have : (n₁:ℝ) ≤ (n:ℝ) := by exact_mod_cast le_max_right n₀ n₁
    linarith
  refine ⟨n,fun y hy => ⟨⟨ball_subset_closedBall (ball_subset_ball hnr (hr hy)),?_⟩,hAH hy⟩⟩
  exact ((one_div_le_one_div_of_le (by positivity) hn₁').trans hn₁.le).trans (hmin hy)

/-- A successful direct prefix in the prescribed receiving interval
belongs to some compact measurable observation event. -/
theorem direct_prefix_record {c : Curve} {I L : Set ℝ} {K : Set Sph}
    (hI : IsOpen I) (hIc : Iᶜ.Nonempty) (h0I : 0 ∈ I) (hLI : L ⊆ I)
    (hL : realPt '' L ⊆ K) (hstart : c.start = pt 0)
    (h : ConfinedLanding c L univ ∅ True) :
    ∃ n, CLQ K (pt '' innerRecord I n) ∅ c := by
  obtain ⟨t,ht,hland,-,-,hdir⟩ := h
  let P := c.run '' Icc 0 t
  have hPc : IsCompact P := isCompact_Icc.image (N17_2Window.continuous_run c)
  have hPfin : P ⊆ range pt := by
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact ⟨0,hstart.symm⟩
    rcases hs.2.eq_or_lt with rfl | hst
    · obtain ⟨x,hx,he⟩ := hland
      exact ⟨x,he⟩
    · obtain ⟨z,hz,he⟩ := hdir trivial ⟨s,⟨hs0,hst⟩,rfl⟩
      exact ⟨z,he⟩
  let A := value '' P
  have hAc : IsCompact A := hPc.image_of_continuousOn (by
    intro z hz
    obtain ⟨v,rfl⟩ := hPfin hz
    exact (N1_1.continuousAt_value v).continuousWithinAt)
  have hAn : A.Nonempty := ⟨value (c.run 0),mem_image_of_mem value ⟨0,⟨le_rfl,ht.1.le⟩,rfl⟩⟩
  have hsubset : A ⊆ collarOpen I ∩ QuantumZipper.Hbar := by
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [show c.run 0 = pt 0 from hstart]
      exact ⟨Or.inr h0I,by change 0 ≤ (0:ℂ).im; simp⟩
    rcases hs.2.eq_or_lt with rfl | hst
    · obtain ⟨x,hx,he⟩ := hland
      rw [← he]
      exact ⟨Or.inr (hLI hx),by change 0 ≤ (x:ℂ).im; simp⟩
    · obtain ⟨z,hz,he⟩ := hdir trivial ⟨s,⟨hs0,hst⟩,rfl⟩
      rw [← he]
      exact ⟨Or.inl hz,(show 0 < z.im from hz).le⟩
  obtain ⟨n,hn⟩ := exists_innerRecord hI hIc hAc hAn
    (hsubset.trans inter_subset_left) (hsubset.trans inter_subset_right)
  have hP : P ⊆ pt '' innerRecord I n := by
    intro z hz
    obtain ⟨v,rfl⟩ := hPfin hz
    exact ⟨v,hn ⟨pt v,hz,rfl⟩,rfl⟩
  refine ⟨n,clq_of (T := pt '' innerRecord I n) (d := True) hL subset_rfl subset_rfl isOpen_empty ?_⟩
  exact ⟨t,ht,hland,hP,fun s hs hn => (hn (hdir trivial ⟨s,hs,rfl⟩)).elim,hdir⟩

end IGBlueprint.Lib.N5_4
