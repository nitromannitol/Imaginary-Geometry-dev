import IGBlueprint.Lib.N72_8FinTsrCht
import IGBlueprint.Lib.N72_8FinSlrRun
import IGBlueprint.Lib.N72_8FinInnDefs

/-!
# Node 72.8, `SeenReal`: the walk along the curve

`go`: the clock of the walk along the curve, and the place of the walk in the tube. `pack`: the open set about the piece; its real points go to real points. `runs_of`: the walk runs along the
curve up to a constant `n · 2π χ`. `clear_of`: if `n = 0` it is a clear walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (passageField WalkTests Calibrated)
open IGBlueprint.Lib.N72_7Fin (chord_fin)
open IGBlueprint.Lib.N72_8Fin.Lnr (pl pl_valid)
open Goi (plane)

variable {k : ℝ} {W : Window} {g : Fld W} {A : ℝ → ℂ} {t a₀ η : ℝ} {v : Word} {Z : Stage} {h : HField} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {N : Set ℂ} {κ : ℝ → ℝ} {l r : ℝ}
  {s : Side} {τ : Tube} {b : Steps} {G : HField} {σ : ℝ → ℝ} {F : SphereMap} {p : ConeProfile} {x : DiskPair} {X : Curve} {S : WalkTests}

/-- The walk. -/
def wlk (k : ℝ) (s : Side) (b : Steps) (G : HField) : Curve := (Outward.result k b (pl s) G).state.past

/-- The points of the tube near which the field is known, and the real points go to real points. -/
def ok (Ψ : ℂ → ℂ) (τ : Tube) : Set ℂ := {z | ∃ ρ > 0, H ∩ ball z ρ ⊆ points τ.V ∧ ∀ y : ℝ, (y : ℂ) ∈ ball z ρ → (Ψ (τ.ψ y)).im = 0}

theorem ok_open : IsOpen (ok Ψ τ) := Metric.isOpen_iff.2 fun z ⟨ρ, hρ, h1, h2⟩ => ⟨ρ / 2, half_pos hρ, fun w hw => by
  have h3 : ball w (ρ / 2) ⊆ ball z ρ := ball_subset_ball' (by rw [mem_ball] at hw; linarith)
  exact ⟨ρ / 2, half_pos hρ, fun u hu => h1 ⟨hu.1, h3 hu.2⟩, fun y hy => h2 y (h3 hy)⟩⟩

/-- **The clock of the walk along the curve.** -/
theorem go (T : Tail k g A t a₀ η v Z h Ψ α N κ l r) (B : Twin k s v Z h N (κ r) τ b G σ) (E : Ext τ N F) :
    ContinuousOn (σ ∘ κ) (Icc l r) ∧ StrictMonoOn (σ ∘ κ) (Icc l r) ∧ MapsTo (σ ∘ κ) (Icc l r) (Ioo 0 1) ∧
      ∀ o ∈ Icc l r, ∃ z ∈ ok Ψ τ, 0 ≤ z.im ∧ (wlk k s b G).run ((σ ∘ κ) o) = pt z ∧ A o = Ψ (τ.ψ z) := by
  have hτ := B.good
  have hlr : l ≤ r := (T.left.trans T.right).le
  have hr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  have m : MapsTo κ (Icc l r) (Icc 0 (κ r)) := fun o ho => ⟨(T.mem ho).1.le, T.mono.monotoneOn ho hr ho.2⟩
  have z0 : (0 : ℝ) ∈ Icc 0 (κ r) := ⟨le_rfl, (T.mem hr).1.le⟩
  have pos : ∀ o ∈ Icc l r, 0 < σ (κ o) := fun o ho => by have := B.mono z0 (m ho) (T.mem ho).1; rwa [B.zero] at this
  refine ⟨B.clk.comp T.clk m, fun o ho o' ho' hoo => B.mono (m ho) (m ho') (T.mono ho ho' hoo), fun o ho => ⟨pos o ho, (B.mem (m ho)).2⟩, fun o ho => ?_⟩
  obtain ⟨z, z1, z2, z3⟩ := B.run _ (m ho)
  have hA : A o = Ψ (τ.ψ z) := by rw [T.run o ho, z2]; rfl
  have cV : IsOpen (points τ.V) := τ.V.isOpen
  rcases z3 with h1 | ⟨y, hy, rfl, ρ, hρ, h1⟩
  · obtain ⟨ρ, hρ, h2⟩ := Metric.isOpen_iff.1 cV z h1
    refine ⟨z, ⟨ρ, hρ, fun u hu => h2 hu.2, fun y hy => ?_⟩, le_of_lt (hτ.up h1), z1, hA⟩
    have h3 : 0 < ((y : ℂ)).im := hτ.up (h2 hy)
    rw [Complex.ofReal_im] at h3; exact absurd h3 (lt_irrefl _)
  · have y0 : ∀ y : ℝ, (0 : ℝ) ≤ (y : ℂ).im := fun y => by simp
    have yne : y ≠ 0 := fun h0 => by
      have h2 : (wlk k s b G).run (σ (κ o)) = (wlk k s b G).run 0 := by
        refine z1.trans (Eq.trans ?_ (show (wlk k s b G).run 0 = pt 0 from B.chord.1).symm)
        rw [h0, Complex.ofReal_zero]
      exact (pos o ho).ne' (B.simple (Ico_subset_Icc_self (B.mem (m ho))) ⟨le_rfl, zero_le_one⟩ h2)
    have rl : ∀ y ∈ τ.J, τ.ψ y = ((τ.ψ y).re : ℂ) := fun y hy => Complex.ext rfl (by rw [(hτ.real y hy).1, Complex.ofReal_im])
    have xne : (τ.ψ y).re ≠ 0 := fun h0 => by
      have h2 : τ.ψ y = τ.ψ ((0 : ℝ) : ℂ) := by rw [rl y hy, h0, Complex.ofReal_zero, hτ.zero]
      exact yne (Complex.ofReal_injective (E.inj' (y0 y) (y0 0) h2))
    have h2 := T.off _ (m ho) _ xne (by rw [z2]; exact congrArg pt (rl y hy))
    have hN : (((τ.ψ y).re : ℝ) : ℂ) ∈ N := rl y hy ▸ (E.mem hτ (y0 y)).1
    rcases T.real _ hN xne with h3 | ⟨-, -, h3⟩
    · exact absurd h2 h3.ne'
    have c1 : ContinuousAt (fun y' : ℝ => (τ.ψ y').re) y := by
      have c2 : ContinuousOn (fun y' : ℝ => (τ.ψ y').re) univ := Complex.continuous_re.comp_continuousOn (E.psi_cont.comp Complex.continuous_ofReal.continuousOn fun y' _ => y0 y')
      exact (continuousOn_univ.1 c2).continuousAt
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 ((c1.eventually h3).and (hτ.opn.mem_nhds hy))
    refine ⟨y, ⟨min ρ δ, lt_min hρ hδ, fun u hu => h1 ⟨hu.1, ball_subset_ball (min_le_left _ _) hu.2⟩, fun y' hy' => ?_⟩, y0 y, z1, hA⟩
    have h5 : y' ∈ ball y δ := by
      have := ball_subset_ball (min_le_right ρ δ) hy'
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at this
      rwa [mem_ball, Real.dist_eq]
    obtain ⟨h6, h7⟩ := h4 y' h5
    rw [rl y' h7]; exact h6

/-- **The open set about the piece.** -/
theorem pack (T : Tail k g A t a₀ η v Z h Ψ α N κ l r) (B : Twin k s v Z h N (κ r) τ b G σ) (E : Ext τ N F) (hA : ∀ o ∈ Icc l r, X.run o = pt (A o)) :
    ∃ (O : Region) (V : Window), IsOpen O ∧ onSphere V = O ∩ half ∧ V ≤ τ.V ∧ (∀ y : ℝ, realPt y ∈ O → tf Ψ F (realPt y) ∈ frontier half) ∧
      ((wlk k s b G).part ((σ ∘ κ) l) ((σ ∘ κ) r)).trace ⊆ O ∧ ((wlk k s b G).part ((σ ∘ κ) l) ((σ ∘ κ) r)).map (tf Ψ F) = X.part l r ∧
      (∀ o ∈ Icc l r, tf Ψ F ((wlk k s b G).run ((σ ∘ κ) o)) = X.run o) ∧
      ∀ w ∈ Icc ((σ ∘ κ) l) ((σ ∘ κ) r), tf Ψ F ((wlk k s b G).run w) ∈ half → (wlk k s b G).run w ∈ half := by
  obtain ⟨c1, c2, c3, c4⟩ := go T B E
  have hlr : l ≤ r := (T.left.trans T.right).le
  have ml : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have mr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  have fr : ∀ {z : ℂ}, z.im = 0 → pt z ∈ frontier half := fun {z} hz => by
    have e : z = (z.re : ℂ) := Complex.ext rfl (by rw [hz, Complex.ofReal_im])
    rw [e]; exact N47_2Fin.realPt_front _
  have sur : ∀ w ∈ Icc ((σ ∘ κ) l) ((σ ∘ κ) r), ∃ o ∈ Icc l r, (σ ∘ κ) o = w := fun w hw => intermediate_value_Icc hlr c1 hw
  have run : ∀ o ∈ Icc l r, tf Ψ F ((wlk k s b G).run ((σ ∘ κ) o)) = X.run o := fun o ho => by
    obtain ⟨z, -, z1, z2, z3⟩ := c4 o ho
    rw [z2, tf_pt E z1, ← z3, hA o ho]
  have opV : IsOpen (ok Ψ τ ∩ H) := ok_open.inter N59_2Fin.isOpen_uh
  refine ⟨pt '' ok Ψ τ, ⟨ok Ψ τ ∩ H, opV⟩, OnePoint.isOpenEmbedding_coe.isOpenMap _ ok_open, ?_, ?_, ?_, ?_, ?_, run, ?_⟩
  · show pt '' (ok Ψ τ ∩ H) = pt '' ok Ψ τ ∩ pt '' H
    exact image_inter OnePoint.coe_injective
  · rintro z ⟨⟨ρ, hρ, h1, -⟩, hz⟩
    exact h1 ⟨hz, mem_ball_self hρ⟩
  · rintro y ⟨z, ⟨ρ, hρ, -, h2⟩, e⟩
    obtain rfl : z = (y : ℂ) := OnePoint.coe_injective e
    have h3 := fr (h2 y (mem_ball_self hρ))
    rwa [← tf_pt (Ψ := Ψ) E (by simp : (0 : ℝ) ≤ (y : ℂ).im)] at h3
  · rw [N60_4Fin.part_tr _ (c3 ml).1.le (c2.monotoneOn ml mr hlr) (c3 mr).2.le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨o, ho, rfl⟩ := sur w hw
    obtain ⟨z, z0, -, z2, -⟩ := c4 o ho
    exact ⟨z, z0, z2.symm⟩
  · exact Slr.piece_clock (tf_cont T B.good E) B.chord.2.2 hlr c1 c2.monotoneOn (c3.mono_right Ioo_subset_Icc_self) run
  · intro w hw h1
    obtain ⟨o, ho, rfl⟩ := sur w hw
    obtain ⟨z, ⟨ρ, hρ, -, h2⟩, z1, z2, z3⟩ := c4 o ho
    rw [z2] at h1 ⊢
    rcases z1.eq_or_lt with h0 | h0
    · exfalso
      have e : z = (z.re : ℂ) := Complex.ext rfl (by rw [← h0, Complex.ofReal_im])
      have h3 := h2 z.re (by rw [← e]; exact mem_ball_self hρ)
      rw [← e] at h3
      rw [tf_pt E z1] at h1
      obtain ⟨u, hu, e'⟩ := h1
      rw [← OnePoint.coe_injective e'] at h3
      exact (show 0 < u.im from hu).ne' h3
    · exact ⟨z, h0, rfl⟩

end IGBlueprint.Lib.N72_8Fin.Tsn
