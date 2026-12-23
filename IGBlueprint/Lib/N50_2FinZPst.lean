import IGBlueprint.Lib.N50_2FinZKap
import IGBlueprint.Lib.N50_2FinChd
import IGBlueprint.Lib.N49_2FinSml

/-!
# Node 50.2, step `LastStep`: the clock of the radial path

`LvP.post`: a clock after a change of its values. `clk_tgt`: after the time of the label `z` there is a clock for the component of the target whose
values are the capacity times of the radial path to the target; at a time of increase the contour is the chart of the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2Fin (pathF)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N36_2Fin (Prj Lnk fw vis rm usr usr_mem usr_inv usr_lt usr_cont)

local notation "I" => unitInterval

theorem LvP.post {c : Contour} {u : ℂ} {J : Set ℝ} {s₀ : ℝ} {a ρ : ℝ → ℝ} (h : LvP c u J (Ici s₀) a) (hJ : MapsTo a J (Ici s₀))
    (r1 : StrictMonoOn ρ (Ici s₀)) (r2 : ContinuousOn ρ (Ici s₀)) (r3 : ∀ s ∈ Ici s₀, ∃ t ∈ Ici s₀, ρ t = s) : LvP c u J (Ici s₀) (ρ ∘ a) where
  cont := r2.comp h.cont hJ
  mono x hx y hy hxy := r1.monotoneOn (hJ hx) (hJ hy) (h.mono hx hy hxy)
  onto s hs := by
    obtain ⟨t, ht, rfl⟩ := r3 s hs
    obtain ⟨x, hx, rfl⟩ := h.onto t ht
    exact ⟨x, hx, rfl⟩
  same x hx y hy := (r1.injOn.eq_iff (hJ hx) (hJ hy)).trans (h.same x hx y hy)

/-- The change of a clock from `s₀` on by a map of the unit interval. -/
def rho (ψ : ℝ → ℝ) (s₀ s : ℝ) : ℝ := s₀ + clk (ψ (usr (s - s₀)))

theorem rho_facts {ψ : ℝ → ℝ} (h : Mon ψ 0 1 0 1) (hs : StrictMonoOn ψ (Icc 0 1)) (s₀ : ℝ) :
    StrictMonoOn (rho ψ s₀) (Ici s₀) ∧ ContinuousOn (rho ψ s₀) (Ici s₀) ∧ (∀ s ∈ Ici s₀, ∃ t ∈ Ici s₀, rho ψ s₀ t = s) ∧ rho ψ s₀ s₀ = s₀ := by
  have h1 : ∀ {s}, s ∈ Ici s₀ → usr (s - s₀) ∈ Icc (0:ℝ) 1 ∧ usr (s - s₀) < 1 := fun hs => usr_mem (sub_nonneg.2 hs)
  have h2 : ∀ {x}, x ∈ Icc (0:ℝ) 1 → x < 1 → ψ x ∈ Ico (0:ℝ) 1 := fun hx hx1 => ⟨(h.maps _ hx).1, by
    rw [← h.right zero_le_one]; exact hs hx ⟨zero_le_one, le_rfl⟩ hx1⟩
  refine ⟨fun x hx y hy hxy => ?_, ?_, fun s hs' => ?_, ?_⟩
  · exact add_lt_add_right (clk_lt (h2 (h1 hx).1 (h1 hx).2).1 (hs (h1 hx).1 (h1 hy).1 (usr_lt (sub_nonneg.2 hx) (sub_lt_sub_right hxy s₀)))
      (h2 (h1 hy).1 (h1 hy).2).2) s₀
  · refine continuousOn_const.add (clk_cont.comp (h.cont.comp (fun x hx => ?_) fun x hx => (h1 hx).1) fun x hx => (h2 (h1 hx).1 (h1 hx).2).2)
    exact ((usr_cont (sub_nonneg.2 hx)).comp (f := fun t => t - s₀) (continuous_id.sub continuous_const).continuousAt).continuousWithinAt
  · obtain ⟨x, hx, e⟩ := h.surj _ (h1 hs').1
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun e' => by rw [e', h.right zero_le_one] at e; exact (h1 hs').2.ne e.symm
    refine ⟨s₀ + clk x, le_add_of_nonneg_right (clk_nonneg hx.1 hx1), ?_⟩
    unfold rho
    rw [add_sub_cancel_left, usr_clk hx1, e, clk_usr (sub_nonneg.2 hs')]; ring
  · unfold rho
    rw [sub_self, show usr 0 = 0 by unfold usr; rw [zero_div], h.left zero_le_one]; unfold clk; simp

variable {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ}

theorem lc_ball (Rr : Rgd d.q (RT d.K d.q d.g)) (t : ℝ≥0) : Complex.exp (Complex.I * lc (RT d.K d.q d.g) t) ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_exp]
  exact Real.exp_le_one_iff.2 (by have := lc_im Rr.gen t; simpa using this)

/-- The chart of the tip. -/
theorem tip_Mh (hc : d.clean) (S : Site d) (Rr : Rgd d.q (RT d.K d.q d.g)) (t : ℝ≥0) :
    d.inC (diskToHalf d.q (pt ((RT d.K d.q d.g).tip t))) = pt (Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) t)) + d.u) := by
  rw [← Mh_eq hc S (lc_ball Rr t), ← lc_exp Rr.gen d.q Rr.start t]; rfl

/-- **The clock of the radial path.** -/
theorem clk_tgt (M : Mk d q L R a b) (hc : d.clean) (S : Site d) (hwin : points (d.C.window d.z) = rm d.c d.u (d.c.through d.z))
    (Rr : Rgd d.q (RT d.K d.q d.g)) (hm : (upF d).projectsTo half (pt d.q) ((RT d.K d.q d.g).path.map (diskToHalf d.q))) (s₀ : ℝ) :
    d.c.through d.z < d.c.through d.u ∧ ∃ α : ℝ → ℝ, LvP d.c d.u (Ico (d.c.through d.z) (d.c.through d.u)) (Ici s₀) α ∧ α (d.c.through d.z) = s₀ ∧
      ∀ t, d.c.through d.z < t → t < d.c.through d.u →
        (¬∃ x y, d.c.through d.z ≤ x ∧ x < t ∧ t < y ∧ y < d.c.through d.u ∧ α x = α y) →
        ∃ r : ℝ≥0, α t = s₀ + r ∧ d.c.η t = Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) r)) + d.u := by
  obtain ⟨g, N⟩ : ∃ g, Lnk (upF d) d.inC (fw d.c d.z) (vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  obtain ⟨Q, P⟩ := (N36_2Fin.projects_iff (by rw [N.trace]; exact subset_closure ⟨_, S.q_mem, rfl⟩) (by
    rw [N.start]; intro e
    have := S.q_mem
    rw [OnePoint.coe_injective e] at this
    exact lt_irrefl (0:ℝ) this)).1 hm
  obtain ⟨hT, α, h1, h2, h3⟩ := clk_two M hc S hwin N P s₀
  obtain ⟨φ, P1, P2, P3⟩ := half_clock Rr.whole S.q_mem
  have Mφ : Mon φ 0 1 0 1 := P1
  obtain ⟨ψ, M1, M2, M3⟩ := Mφ.inv P2
  obtain ⟨r1, r2, r3, r4⟩ := rho_facts M1 M2 s₀
  have hJ : MapsTo α (Ico (d.c.through d.z) (d.c.through d.u)) (Ici s₀) := fun t ht => by
    show s₀ ≤ α t; rw [← h2]; exact h1.mono ⟨le_rfl, hT⟩ ht ht.1
  refine ⟨hT, rho ψ s₀ ∘ α, h1.post hJ r1 r2 r3, by show rho ψ s₀ (α _) = s₀; rw [h2, r4], fun t t1 t2 t3 => ?_⟩
  obtain ⟨r, hr, e1, e2⟩ := h3 t t1 t2 fun ⟨x, y, x1, x2, x3, x4, e⟩ => t3 ⟨x, y, x1, x2, x3, x4, congrArg (rho ψ s₀) e⟩
  have hu := usr_mem hr
  obtain ⟨x, hx, ex⟩ := Mφ.surj _ hu.1
  have ex' : ψ (usr r) = x := by rw [← ex]; exact M3 x hx
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun e' => by rw [e', Mφ.right zero_le_one] at ex; exact hu.2.ne ex.symm
  refine ⟨⟨clk x, clk_nonneg hx.1 hx1⟩, ?_, ?_⟩
  · show s₀ + clk (ψ (usr (α t - s₀))) = s₀ + clk x
    rw [e1, add_sub_cancel_left, ex']
  · rw [← ex, P3 x hx] at e2
    unfold pathF at e2
    rw [ite_eq_left hx1, show (x / (1 - x)).toNNReal = ⟨clk x, clk_nonneg hx.1 hx1⟩ from Subtype.ext (Real.coe_toNNReal _ (clk_nonneg hx.1 hx1))] at e2
    exact (OnePoint.coe_injective ((tip_Mh hc S Rr _).symm.trans e2)).symm

end IGBlueprint.Lib.N50_2Fin.LastZ
