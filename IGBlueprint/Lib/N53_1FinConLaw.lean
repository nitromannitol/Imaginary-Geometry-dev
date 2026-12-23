import IGBlueprint.Lib.N53_1FinConStr
import IGBlueprint.Lib.N53_1FinConCtc
import IGBlueprint.Lib.N53_1FinFloDefs

/-!
# Node 53.1: the unsigned field of a cell, given the walls

`ufd_ae`: given the walls the unsigned field of a cell has the law `UU`. `Cod`: the curves of this field and the curves of a field of the plane which agrees with it in a
small disk. `cod_ae`: almost every field has these properties, for all rational disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Basis codeO ratW Conf conf_of sc_convex)
open IGBlueprint.Lib.N28_4Fin (sd good)
open IGBlueprint.Lib.N28_2Fin (ratC)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N36_2Fin (ang Wp)
open IGBlueprint.Lib.N48_4Fin (sgn)

variable {K : ℝ} {p : Seed} {l : Lens}

theorem law_unsigned (hK : narrow K) : (gapHeights (dual K)).law.map (fun f => shift f (π * chi (dual K))) = UU K := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := N36_2Fin.flw hK.1
  obtain ⟨a1, a2⟩ := N47_2Fin.gff_of_law (N40_4Fin.heights_valid (dual K))
  have hv : (plainHeights (dual (dual K))).valid := fun x hx => by
    have hx0 : x ≠ 0 := by simpa [plainHeights] using hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · filter_upwards [gt_mem_nhds h] with z hz; simp [plainHeights, h, hz]
    · filter_upwards [lt_mem_nhds h] with z hz; simp [plainHeights, not_lt.2 h.le, not_lt.2 (le_of_lt hz)]
  refine ExtMillerWu.map_field hk hv (InteractingSLE.WangWu.isGFFWithBoundaryData_congr (fun x _ => ?_) (N14_1.gff_boundary_shift a2 _))
  show (if x < 0 then IGBlueprint.lp (dual K) else -IGBlueprint.lp (dual K)) - π * chi (dual K) + π * chi (dual K) = if x < 0 then lam _ else -lam _
  rw [sub_add_cancel]; rfl

theorem cel_ufd (hp : p.q = dual K) (G : HGraph) (g : PlaneField) : cel K G p g l = N48_1Fin.pairG K G (signedIn (dual K) (ufd p l g)) := by
  unfold cel Lens.signedGap ufd; rw [hp]

/-- **Given the walls the unsigned field of a cell has the law of the half-plane.** -/
theorem ufd_ae (hK : narrow K) (hp : p.q = dual K) {μ : Measure PlaneField} (h : HasLawOn μ (l.field p 0) (gapHeights p.q).law) {Q : HField → Prop}
    (hQ : ∀ᵐ g ∂UU K, Q g) : ∀ᵐ y ∂μ, Q (ufd p l y) := by
  obtain ⟨h1, h2⟩ := h
  rw [hp] at h2
  rw [← law_unsigned hK, ← h2] at hQ
  have h3 := ae_of_ae_map h1 (ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable hQ)
  filter_upwards [h3] with y hy
  unfold ufd; rw [hp]; exact hy

/-- The curves of the field `g` of the half-plane and of a field of the plane which agrees with it in a disk. The lists of the plane: the dyadic points and the point `v`. -/
structure Cod {ι : Type} (k : ℝ) (l : Lens) (q : ℕ → ℂ) (w : ι → Window × Window) (x v : ℂ) (g : HField) : Prop where
  tr : ∀ (e : Side) (p : Ix q w), (cds k (ang e) q w g p).trace ⊆ pt '' H
  str : ∀ (e : Side) (c : ℚ × ℚ) (ρ : ℚ) (m : ℤ), ball (ratC c) ρ ⊆ H → ∀ h : PlaneField, Part k (ballWin (ratC c) ρ) l.project (chg l (2 * π * m)) g h →
    ∀ u ∈ N31_2Fin.dy, ∀ i₂ : Wp, u ∈ points (ratW _ i₂).1 → closure (points (ratW _ i₂).2) ⊆ l.project '' ball (ratC c) ρ →
      Pcs (codeO (sd k) u (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h))
        fun p : Ix q w => (cds k (ang e) q w g p).map (atInfinity l.project)
  ini : ∀ (e : Side) (c : ℚ × ℚ) (ρ : ℚ) (m : ℤ), ball (ratC c) ρ ⊆ H → x ∈ ball (ratC c) ρ →
    ∀ h : PlaneField, Part k (ballWin (ratC c) ρ) l.project (chg l (2 * π * m)) g h →
    ∀ i₂ : Wp, v ∈ points (ratW _ i₂).1 → closure (points (ratW _ i₂).2) ⊆ l.project '' ball (ratC c) ρ →
      ∀ p : Ix q w, q p.1.1 = x → ball (ratC c) ρ ⊆ points (w p.1.2).1 →
        ∃ C₀ : Curve, C₀.Prefix (cds k (ang e) q w g p) ∧ C₀.trace ⊆ pt '' ball (ratC c) ρ ∧
          C₀.map (atInfinity l.project) = codeO (sd k) v (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h)

/-- **Almost every field has these curves.** -/
theorem cod_ae {k : ℝ} (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) (hv : l.valid) (hi : InjOn l.project H) {ι : Type} [Countable ι] {q : ℕ → ℂ}
    (hq : denseList hWin q) {w : ι → Window × Window} (hw : Basis (points hWin) w) {x v : ℂ} (hxv : l.project x = v) :
    ∀ᵐ g ∂gffLaw hWin m, Cod k l q w x v g := by
  have hd := cht_diff hv
  have conf : ∀ (c : ℚ × ℚ) (ρ : ℚ) (n : ℤ), ball (ratC c) ρ ⊆ H → (ball (ratC c) (ρ:ℝ)).Nonempty →
      ∃ V : Window, points V = l.project '' ball (ratC c) ρ ∧ ∃ G, Conf (ballWin (ratC c) ρ) V l.project G (chg l (2 * π * n)) := fun c ρ n hc hne => by
    have e : points (ballWin (ratC c) (ρ:ℝ)) = ball (ratC c) ρ := isOpen_ball.interior_eq
    obtain ⟨h1, h2⟩ := chg_lift hv n
    have hsc := sc_convex (W := ballWin (ratC c) (ρ:ℝ)) (by rw [e]; exact convex_ball _ _) (by rw [e]; exact hne) (by
      rw [e]; exact fun h => (NormedSpace.unbounded_univ ℝ ℂ) (h ▸ isBounded_ball))
    obtain ⟨h3, h4⟩ := conf_of hsc (hd.mono (by rw [e]; exact hc)) (hi.mono (by rw [e]; exact hc)) (h1.mono (by rw [e]; exact hc)) fun u hu => h2 u (hc (e ▸ hu))
    exact ⟨_, h3.trans (by rw [e]), _, h4⟩
  have e : ∀ (c : ℚ × ℚ) (ρ : ℚ), points (ballWin (ratC c) (ρ:ℝ)) = ball (ratC c) ρ := fun c ρ => isOpen_ball.interior_eq
  have h1 : ∀ᵐ g ∂gffLaw hWin m, ∀ (e : Side) (c : ℚ × ℚ) (ρ : ℚ) (m : ℤ), ball (ratC c) ρ ⊆ H → ∀ h : PlaneField, Part k (ballWin (ratC c) ρ) l.project (chg l (2 * π * m)) g h →
      ∀ u ∈ N31_2Fin.dy, ∀ i₂ : Wp, u ∈ points (ratW _ i₂).1 → closure (points (ratW _ i₂).2) ⊆ l.project '' ball (ratC c) ρ →
      Pcs (codeO (sd k) u (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h))
        fun p : Ix q w => (cds k (ang e) q w g p).map (atInfinity l.project) := by
    have : ∀ (s : Side) (c : ℚ × ℚ) (ρ : ℚ) (n : ℤ), ∀ u ∈ N31_2Fin.dy, ∀ i₂ : Wp, ∀ᵐ g ∂gffLaw hWin m, ball (ratC c) ρ ⊆ H → u ∈ points (ratW _ i₂).1 →
        closure (points (ratW _ i₂).2) ⊆ l.project '' ball (ratC c) ρ → ∀ h : PlaneField, Part k (ballWin (ratC c) ρ) l.project (chg l (2 * π * n)) g h →
        Pcs (codeO (sd k) u (ang s * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h))
          fun p : Ix q w => (cds k (ang s) q w g p).map (atInfinity l.project) := fun s c ρ n u hu i₂ => by
      by_cases h : ball (ratC c) (ρ:ℝ) ⊆ H ∧ u ∈ points (ratW _ i₂).1 ∧ closure (points (ratW _ i₂).2) ⊆ l.project '' ball (ratC c) ρ
      · obtain ⟨a1, a2, a3⟩ := h
        have hne : (ball (ratC c) (ρ:ℝ)).Nonempty := by
          obtain ⟨y, hy, -⟩ := a3 (((N43_1Fin.ratW_basis (univ : Set ℂ)).pair i₂).ins.2.trans subset_closure (subset_closure a2)); exact ⟨y, hy⟩
        obtain ⟨V, hV, G, C⟩ := conf c ρ n a1 hne
        filter_upwards [str_part hk hm C (by show points _ ⊆ _; rw [e]; exact a1) hd.continuousOn a2 (by rw [hV]; exact a3) s hq hw] with g hg _ _ _ h hh using hg h hh
      · exact ae_of_all _ fun g h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    have h2 := ae_all_iff.2 fun s => ae_all_iff.2 fun c => ae_all_iff.2 fun ρ => ae_all_iff.2 fun n => (ae_ball_iff N31_2Fin.countable_dy).2 fun u hu =>
      ae_all_iff.2 fun i₂ => this s c ρ n u hu i₂
    filter_upwards [h2] with g hg s c ρ n a1 h hh u hu i₂ a2 a3 using hg s c ρ n u hu i₂ a1 a2 a3 h hh
  have h3 : ∀ᵐ g ∂gffLaw hWin m, ∀ (e : Side) (c : ℚ × ℚ) (ρ : ℚ) (m : ℤ) (i₂ : Wp), ball (ratC c) ρ ⊆ H → x ∈ ball (ratC c) ρ → v ∈ points (ratW _ i₂).1 →
      closure (points (ratW _ i₂).2) ⊆ l.project '' ball (ratC c) ρ → ∀ h : PlaneField, Part k (ballWin (ratC c) ρ) l.project (chg l (2 * π * m)) g h →
      ∀ p : Ix q w, q p.1.1 = x → ball (ratC c) ρ ⊆ points (w p.1.2).1 →
        ∃ C₀ : Curve, C₀.Prefix (cds k (ang e) q w g p) ∧ C₀.trace ⊆ pt '' ball (ratC c) ρ ∧
          C₀.map (atInfinity l.project) = codeO (sd k) v (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun c => ae_all_iff.2 fun ρ => ae_all_iff.2 fun n => ae_all_iff.2 fun i₂ => ?_
    by_cases h : ball (ratC c) (ρ:ℝ) ⊆ H ∧ x ∈ ball (ratC c) ρ ∧ v ∈ points (ratW _ i₂).1 ∧ closure (points (ratW _ i₂).2) ⊆ l.project '' ball (ratC c) ρ
    · obtain ⟨a1, a2, a3, a4⟩ := h
      obtain ⟨V, hV, G, C⟩ := conf c ρ n a1 ⟨x, a2⟩
      filter_upwards [ini_part hk hm C (by show points _ ⊆ _; rw [e]; exact a1) (by rw [e]; exact a2) hxv a3 (by rw [hV]; exact a4) s hw] with g hg _ _ _ _ h hh p hp hpD
      have := hg h hh p hp (by show points _ ⊆ _; rw [e]; exact hpD)
      rwa [e] at this
    · exact ae_of_all _ fun g h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
  have h4 : ∀ᵐ g ∂gffLaw hWin m, ∀ (e : Side) (p : Ix q w), (cds k (ang e) q w g p).trace ⊆ pt '' H := by
    obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
    refine ae_all_iff.2 fun e => ae_all_iff.2 fun p => ?_
    filter_upwards [N43_1Fin.ae_trace hk (N36_2Fin.exists_version hk) hHG hHt hHc hm (ang e) (hw.pair p.1.2) p.2] with g hg
    exact hg.trans (image_mono ((hw.pair p.1.2).ins.2.trans (subset_closure.trans (hw.pair p.1.2).sub)))
  filter_upwards [h1, h3, h4] with g g1 g2 g3
  exact ⟨g3, g1, fun s c ρ n a1 a2 h hh i₂ a3 a4 => g2 s c ρ n i₂ a1 a2 a3 a4 h hh⟩

end IGBlueprint.Lib.N53_1Fin
