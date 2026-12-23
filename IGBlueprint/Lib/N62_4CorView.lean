import IGBlueprint.Lib.N62_4CorRie
import IGBlueprint.Lib.N5_2FinF
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N24_3FinTopo
import IGBlueprint.Lib.N3_2FullBranch

/-! A chart of a half disc, one open interval of its base on which the boundary reading is
constant, and the bank views attached to that interval. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N62_4Cor

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest

/-- A physical chart of the closed half disc of radius `r`, with an argument of its derivative. -/
structure Phys (r : ℝ) (Φ : SphereMap) (a : ℂ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn Φ (pt '' cdisk r)
  inj : InjOn Φ (pt '' cdisk r)
  up : MapsTo Φ (pt '' halfDisk r) half
  diff : DifferentiableOn ℂ (localCoord Φ) (halfDisk r)
  lift : Lift (halfDisk r) (localCoord Φ) a

/-- The chart maps `(l, u)` increasingly into the ray `s`, where the word reads `v`. -/
structure Reads (Φ : SphereMap) (w : Word) (s : Side) (v l u : ℝ) : Prop where
  mono : StrictMonoOn (fun x => (value (Φ (realPt x))).re) (Ioo l u)
  read : ∀ x ∈ Ioo l u, ∃ y ∈ s.ray, Φ (realPt x) = realPt y ∧ y ∉ w.marks ∧ w.cum s |y| = v

/-- The view of the chart through a symmetric map of the disc. -/
def view (w : Word) (Φ : SphereMap) (a : ℂ → ℝ) (c : ℝ) (Q : ℂ → ℂ) (b : ℂ → ℝ) : BankView :=
  ⟨w, Φ ∘ atInfinity (fun z => (c : ℂ) + Q z), fun z => a ((c : ℂ) + Q z) + b z⟩

/-- `Q` uncovers the interval `(l, u)` from its point `c`. -/
def Unc (r l u c : ℝ) (Q : ℂ → ℂ) : Prop :=
  Sym 1 Q ∧ ∀ w, (∃ z ∈ ball (0 : ℂ) 1, (c : ℂ) + Q z = w) ↔ w ∈ slitDisc r l u

variable {r l u c ρ : ℝ} {Q : ℂ → ℂ} {Φ : SphereMap} {a b : ℂ → ℝ} {w : Word}

theorem Unc.mem (h : Unc r l u c Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (c : ℂ) + Q z ∈ slitDisc r l u := (h.2 _).1 ⟨z, hz, rfl⟩

theorem Unc.im_nonneg (h : Unc r l u c Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hi : 0 ≤ z.im) :
    0 ≤ ((c : ℂ) + Q z).im := by
  rw [add_im, ofReal_im, zero_add]
  rcases hi.eq_or_lt with h0 | h0
  · have : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
    rw [this, h.1.real _ (Sym.mem_ball_real.1 (this ▸ hz))]
  · exact (h.1.up z hz h0).le

theorem Unc.im_nonneg_iff (h : Unc r l u c Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ ((c : ℂ) + Q z).im ↔ 0 ≤ z.im := by
  refine ⟨fun h0 => ?_, h.im_nonneg hz⟩
  by_contra hn
  have := h.1.down hz (not_le.1 hn)
  rw [add_im, ofReal_im, zero_add] at h0
  linarith

theorem Unc.maps (h : Unc r l u c Q) (hρ : ρ < 1) :
    MapsTo (atInfinity fun z => (c : ℂ) + Q z) (pt '' cdisk ρ) (pt '' cdisk r) := by
  rintro _ ⟨z, hz, rfl⟩
  have hz1 := cdisk_sub_ball hρ hz
  exact ⟨_, ⟨h.im_nonneg hz1 hz.1, (mem_ball_zero_iff.1 (h.mem hz1).1).le⟩, rfl⟩

theorem Unc.real_mem (h : Unc r l u c Q) {x : ℝ} (hx : |x| < 1) :
    c + (Q x).re ∈ Ioo l u ∧ (c : ℂ) + Q x = ((c + (Q x).re : ℝ) : ℂ) := by
  have h1 := h.mem (Sym.mem_ball_real.2 hx)
  have h2 : (c : ℂ) + Q x = ((c + (Q x).re : ℝ) : ℂ) := by
    rw [ofReal_add, ← h.1.real_eq hx]
  refine ⟨?_, h2⟩
  have := h1.2 (by rw [h2, ofReal_im])
  rwa [h2, ofReal_re] at this

theorem Unc.half (h : Unc r l u c Q) (hρ : ρ < 1) :
    MapsTo (fun z => (c : ℂ) + Q z) (halfDisk ρ) (halfDisk r) := fun z hz => by
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ.le hz.2
  refine ⟨?_, (h.mem hz1).1⟩
  show 0 < ((c : ℂ) + Q z).im
  rw [add_im, ofReal_im, zero_add]
  exact h.1.up z hz1 hz.1

theorem Unc.diff (h : Unc r l u c Q) (hρ : ρ < 1) :
    DifferentiableOn ℂ (fun z => (c : ℂ) + Q z) (halfDisk ρ) :=
  (h.1.diff.const_add _).mono ((halfDisk_sub ρ hρ.le).trans inter_subset_right)

theorem Unc.lift (_h : Unc r l u c Q) (hρ : ρ < 1) (hb : Lift (ball 0 1) Q b) :
    Lift (halfDisk ρ) (fun z => (c : ℂ) + Q z) b := by
  have hs : halfDisk ρ ⊆ ball 0 1 := (halfDisk_sub ρ hρ.le).trans inter_subset_right
  refine ⟨hb.1.mono hs, fun z hz => ?_⟩
  rw [deriv_const_add]
  exact hb.2 z (hs hz)

theorem view_coord : localCoord (view w Φ a c Q b).f = localCoord Φ ∘ fun z => (c : ℂ) + Q z := rfl

/-- **The view is a good bank view.** -/
theorem view_good (hΦ : Phys r Φ a) (hw : w.ready) {s : Side} {v : ℝ} (hR : Reads Φ w s v l u)
    (h : Unc r l u c Q) (hb : Lift (ball 0 1) Q b) (h0 : 0 < ρ) (hρ : ρ < 1) :
    (view w Φ a c Q b).good (semiCap ρ) v s := by
  have hcl : closure (onSphere (semiCap ρ).inside) = pt '' cdisk ρ := closure_outer h0
  have hon : onSphere (semiCap ρ).inside = pt '' halfDisk ρ := onSphere_hCap ρ
  have hp : points (semiCap ρ).inside = halfDisk ρ := points_hCap ρ
  have hE : ContinuousOn (atInfinity fun z => (c : ℂ) + Q z) (pt '' cdisk ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousAt (fun z => (c : ℂ) + Q z) z := continuousAt_const.add
      (h.1.diff.differentiableAt (isOpen_ball.mem_nhds (cdisk_sub_ball hρ hz))).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (f := (OnePoint.some : ℂ → OnePoint ℂ))).1 ?_
    exact ContinuousAt.comp (f := fun z => (c : ℂ) + Q z) OnePoint.continuous_coe.continuousAt h1
  have hreal {x : ℝ} (hx : |x| < 1) : (view w Φ a c Q b).f (realPt x) = Φ (realPt (c + (Q x).re)) :=
    congrArg (fun z => Φ (pt z)) (h.real_mem hx).2
  have hfl {x : ℝ} (hx : x ∈ (semiCap ρ).flat) : |x| < 1 := (flat_mem hx).trans_lt hρ
  unfold BankView.good
  dsimp only
  rw [hcl, hon, hp]
  refine ⟨hw, hΦ.cont.comp hE (h.maps hρ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hΦ.inj.comp ?_ (h.maps hρ)
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
    exact congrArg pt (h.1.inj (cdisk_sub_ball hρ hz) (cdisk_sub_ball hρ hz')
      (add_left_cancel (OnePoint.coe_injective he)))
  · rintro _ ⟨z, hz, rfl⟩
    exact hΦ.up ⟨_, h.half hρ hz, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    rcases hz.1.eq_or_lt with hi | hi
    · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [← hi])
      have hz1 : |z.re| < 1 := Sym.mem_ball_real.1 (hzr ▸ cdisk_sub_ball hρ hz)
      obtain ⟨y, -, hy, -⟩ := hR.read _ (h.real_mem hz1).1
      rw [hzr, show pt ((z.re : ℝ) : ℂ) = realPt z.re from rfl, hreal hz1, hy] at he
      exact OnePoint.coe_ne_infty _ he
    · have hzn : ‖z‖ < 1 := hz.2.trans_lt hρ
      have h1 := hΦ.up ⟨_, h.half (ρ := (‖z‖ + 1) / 2) (by linarith)
        ⟨hi, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩
      obtain ⟨y, -, hy⟩ := h1
      exact OnePoint.coe_ne_infty y (hy.trans he)
  · rw [view_coord]
    exact hΦ.diff.comp (h.diff hρ) (h.half hρ)
  · rw [view_coord]
    exact N14_1.lift_comp_on (N26_2.isOpen_halfDisk ρ) (N26_2.isOpen_halfDisk r) hΦ.diff
      (h.diff hρ) (h.half hρ) hΦ.lift (h.lift hρ hb)
  · intro x hx y hy hxy
    dsimp only
    rw [hreal (hfl hx), hreal (hfl hy)]
    exact hR.mono (h.real_mem (hfl hx)).1 (h.real_mem (hfl hy)).1
      ((add_lt_add_iff_left c).2 (h.1.strictMono (hfl hx) (hfl hy) hxy))
  · intro x hx
    have hx1 := hfl (Ioo_subset_Icc_self hx)
    rw [hreal hx1]
    exact hR.read _ (h.real_mem hx1).1

/-- The field in the chart gives the field in the view. -/
theorem view_read (hΦ : Phys r Φ a) (h : Unc r l u c Q) (hb : Lift (ball 0 1) Q b) (hρ : ρ < 1)
    (k : ℝ) (g : HField) : (view w Φ a c Q b).read (semiCap ρ) k g =
      coordField (hCap ρ) (fun z => (c : ℂ) + Q z) b (chi k)
        (coordField (hCap r) (localCoord Φ) a (chi k) g) := by
  have hpr := points_hCap r
  have hp := points_hCap ρ
  have hs : halfDisk ρ ⊆ ball 0 1 := (halfDisk_sub ρ hρ.le).trans inter_subset_right
  refine (N14_1.coordField_comp_on (chi k) (hpr ▸ hΦ.diff) ?_ ?_ (hpr ▸ hΦ.lift.1) (hp ▸ h.diff hρ)
    ?_ ?_ (hp ▸ (h.lift hρ hb).1) (fun _ _ => rfl) (fun _ _ => rfl) g).symm
  · rw [hpr]
    intro z hz z' hz' he
    obtain ⟨y, hy, hye⟩ := hΦ.up ⟨z, hz, rfl⟩
    obtain ⟨y', hy', hye'⟩ := hΦ.up ⟨z', hz', rfl⟩
    have e1 : localCoord Φ z = y := by show value (Φ (pt z)) = y; rw [← hye]; rfl
    have e2 : localCoord Φ z' = y' := by show value (Φ (pt z')) = y'; rw [← hye']; rfl
    have e3 : Φ (pt z) = Φ (pt z') := by rw [← hye, ← hye', ← e1, ← e2, he]
    exact OnePoint.coe_injective (hΦ.inj ⟨z, halfDisk_sub_cdisk r hz, rfl⟩
      ⟨z', halfDisk_sub_cdisk r hz', rfl⟩ e3)
  · rw [hpr]
    intro z hz
    obtain ⟨y, hy, hye⟩ := hΦ.up ⟨z, hz, rfl⟩
    have e1 : localCoord Φ z = y := by show value (Φ (pt z)) = y; rw [← hye]; rfl
    rw [e1]
    exact hy
  · rw [hp]
    intro z hz z' hz' he
    exact h.1.inj (hs hz) (hs hz') (add_left_cancel he)
  · rw [hp, hpr]; exact h.half hρ

/-- A compact set which avoids the real line outside `(l, u)` is seen in one of the caps. -/
theorem Unc.exhaust (h : Unc r l u c Q) {Z : Set ℂ} (hZ : IsCompact Z) (hs : Z ⊆ slitDisc r l u) :
    ∃ n : ℕ, ∀ w ∈ Z, ∃ z ∈ ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)), (c : ℂ) + Q z = w := by
  have hr (n : ℕ) : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  obtain ⟨n, hn⟩ := hZ.elim_directed_cover
    (fun n : ℕ => (fun z => (c : ℂ) + Q z) '' ball 0 (1 - 1 / ((n : ℝ) + 2)))
    (fun n => N24_3Fin.isOpen_image isOpen_ball ((h.1.diff.const_add _).mono (ball_subset_ball (hr n)))
      fun x hx y hy hxy => h.1.inj (ball_subset_ball (hr n) hx) (ball_subset_ball (hr n) hy)
        (add_left_cancel hxy))
    (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := (h.2 w).2 (hs hw)
      rw [mem_ball_zero_iff] at hz
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      refine mem_iUnion.2 ⟨m, z, mem_ball_zero_iff.2 ?_, rfl⟩
      have : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith)
    (directed_of_isDirected_le fun i j hij => image_mono (ball_subset_ball (by
      have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
      have := one_div_le_one_div_of_le (show (0 : ℝ) < (i : ℝ) + 2 by positivity)
        (show (i : ℝ) + 2 ≤ (j : ℝ) + 2 by linarith)
      linarith)))
  exact ⟨n, fun w hw => hn hw⟩

end IGBlueprint.Lib.N62_4Cor
