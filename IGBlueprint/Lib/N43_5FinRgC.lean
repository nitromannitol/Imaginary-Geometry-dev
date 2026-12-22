import IGBlueprint.Lib.N43_5FinRgB
import IGBlueprint.Lib.N43_3FinRstVal

/-!
# Node 43.5: the kernel of the first arc is a Poisson word

`first_piece`: a mean off the first arc with the boundary values `Post` is a Poisson word, wherever the arc lands. The arc is moved by a
real translation, so that the slit chart of `N43_5FinRgA` and the boundary values of `N43_3FinRstBnk` can be used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (Hbar)
local notation "QH" => QuantumZipper.H

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)
open IGBlueprint.Lib.N43_3Fin.Rst (Run Post Cut BankAt sideInt)

variable {k : ℝ} {b : Steps} {z : ℂ} {γ : Ray} {c : Curve} {x : ℝ} {m : ℂ → ℝ}

/-- The boundary values at the banks of the moved arc. -/
theorem bank_shift (hP : Post k b z γ c m) (r : ℝ) (q : ℚ) (hq : Ray.live (around hWin (z + r)) γ q) :
    ∃ e : PlaneRay, N29_7Fin.Fine e ∧ N27_1Fin.Reads hWin (z + r) γ e q ∧
      BankAt k (z + r) (c.map (translate r)) (fun w => m (w - r)) e q := by
  rw [around_shift] at hq
  obtain ⟨e, h1, h2, h3⟩ := hP.bank q hq
  refine ⟨e, h1, reads_shift r h2, fun f R hf hb hm y hy => ?_⟩
  have h4 := h3 (fun w => f w - r) R ⟨hf.pos, hf.cont.sub continuousOn_const, fun u hu v hv e => hf.inj hu hv (sub_left_injective e),
    hf.diff.sub_const _⟩ (fun y hy => by have := hb y hy; rwa [show f y - r - z = f y - (z + r) by ring]) (fun w hw => by
      have := hm hw
      exact ⟨by have h := (shift_H (-r)).2 this.1; push_cast at h; rwa [← sub_eq_add_neg] at h, fun h => this.2 ((ft_shift c r _).2 h)⟩) y hy
  refine h4.congr fun w => ?_
  rw [show f w - r - z = f w - (z + r) by ring]

/-- The exceptional real points of the chart. -/
def exc (Φ : ℂ → ℂ) (sd ot r : ℝ) (b : Steps) : Finset ℝ :=
  {0, sd, ot} ∪ b.changes.image fun y => Classical.epsilon fun t : ℝ => Φ t = ((y + r : ℝ) : ℂ)

theorem exc_real {cc : Curve} {zz : ℂ} {xx : ℝ} {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot r : ℝ} (P : PlnC cc zz xx Φ τ op sd ot) {t : ℝ}
    (ht : t ∉ exc Φ sd ot r b) (h : t < 0 ∨ ot < t) : Φ t = ((Φ t).re : ℂ) ∧ (Φ t).re ≠ xx ∧ (Φ t).re - r ∉ b.changes := by
  have h1 : Φ t = ((Φ t).re : ℂ) := Complex.ext (by simp) (by
    rcases h with h | h
    · simpa using (P.realL t h.le).1
    · simpa using (P.realR t h.le).1)
  have h2 : (Φ t).re ≠ xx := by
    rcases h with h | h
    · exact (P.ltL t h).ne
    · exact (P.ltR t h).ne'
  refine ⟨h1, h2, fun h3 => ht (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h3, ?_⟩))⟩
  have h4 : Φ t = (((Φ t).re - r + r : ℝ) : ℂ) := by rw [sub_add_cancel]; exact h1
  exact P.injO _ (by simp) (by rw [sub_add_cancel]; exact_mod_cast h2) _ _
    (Classical.epsilon_spec (p := fun s : ℝ => Φ s = (((Φ t).re - r + r : ℝ) : ℂ)) ⟨t, h4⟩) h4

/-- **The mean given the first arc is a Poisson word.** -/
theorem first_piece (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hr : Run z γ c x) (hs : c.Simple) (hi : c.openTrace ⊆ half)
    {M : HField} (hM : HarmonicDist M (off c)) (hg : Grows c.finiteTrace M) (hP : Post k b z γ c (hvalue M)) :
    poissonPieces k (off c) M := by
  refine ⟨hM, fun V hV => ?_⟩
  obtain ⟨r, hx1⟩ : ∃ r : ℝ, x + r = 1 := ⟨1 - x, by ring⟩
  have hA := arcC_shift hz hr hs hi (r := r) (by rw [hx1]; exact one_pos)
  have hr' := run_shift hr r
  obtain ⟨Φ, τ, op, sd, ot, P⟩ := exists_plnC hA
  set l : ArmSlit := ⟨atInfinity Φ, τ, op, sd, ot⟩ with hl
  have hG : Rst.Good l (c.map (translate r)) := good_of_plnC hA P
  have hF0 : localCoord l.f = Φ := rfl
  have hbk := bank_shift hP r
  have hpath := path_of_fine hr'.fine
  obtain ⟨s₁, hs₁⟩ := hpath.ne
  obtain ⟨q₁, hq₁, -⟩ := Rst.exists_rat hr' hs₁ hs₁
  obtain ⟨⟨τ', hC⟩, hconf⟩ := Rst.exists_cut hG hr' hA.seed (by obtain ⟨e, h1, h2, -⟩ := hbk q₁ hq₁; exact ⟨q₁, e, h1, h2⟩)
  obtain ⟨Λ, hΛ⟩ := hC.near.exists_secArg
  have hdiag := Rst.diag_eq hΛ hG.2.2.2.1 hG.2.2.2.2.1
  rw [hF0] at hconf hΛ
  have hup : MapsTo Φ QH QH := fun y hy => (hconf.2.mapsTo hy).1
  -- the moved domain
  have hoffo : IsOpen (off (c.map (translate r))) := Rst.isOpen_off _
  have hU : N42_1Fin.Conf fun w : ℂ => w + ((-r : ℝ) : ℂ) := ⟨by fun_prop, fun u _ v _ e => add_right_cancel e, fun w hw => (shift_H _).2 hw⟩
  have himg : (fun w : ℂ => w + ((-r : ℝ) : ℂ)) '' off (c.map (translate r)) = off c := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(shift_H _).2 hv.1, fun h => hv.2 ((ft_shift c r _).2 (by push_cast at h; rwa [← sub_eq_add_neg] at h))⟩
    · intro hw
      refine ⟨w + r, ⟨(shift_H r).2 hw.1, fun h => hw.2 ?_⟩, by push_cast; ring⟩
      have := (ft_shift c r _).1 h
      rwa [add_sub_cancel_right] at this
  have hEl : Extended l.f half (pt '' off (c.map (translate r))) := by
    have := hG.1
    rwa [half_diffC] at this
  have hext := ext_chart hU (g := translate ((-r : ℝ) : ℂ)) (fun _ _ => rfl) (continuous_translate _).continuousOn hEl sdiff_subset hoffo
  rw [himg] at hext
  have hF := conf_of_ext hext
  set f : SphereMap := translate ((-r : ℝ) : ℂ) ∘ l.f with hf
  have hfΦ : EqOn (localCoord f) (fun w => Φ w - r) H := fun w hw => by
    show Φ w + ((-r : ℝ) : ℂ) = _
    push_cast; ring
  have hVe : V = off c := by
    obtain ⟨w, hw, rfl⟩ := hV
    refine Subset.antisymm (connectedComponentIn_subset _ _) ?_
    have h1 : IsPreconnected (off c) := by
      rw [← hF.2.image_eq]
      exact N29_7Fin.convex_H.isPreconnected.image _ hF.1.continuousOn
    exact h1.subset_connectedComponentIn hw subset_rfl
  subst hVe
  have hα : Lift H (localCoord f) τ := by
    refine ⟨P.lift.1, fun w hw => ?_⟩
    have h1 : localCoord f =ᶠ[𝓝 w] fun w => Φ w - r := eventuallyEq_of_mem (N1_1.isOpen_H.mem_nhds hw) hfΦ
    rw [h1.deriv_eq, deriv_sub_const]
    exact P.lift.2 w hw
  -- the boundary values
  have hw0 : ∀ y ∈ H, word (localCoord f) τ (chi k) M y = hvalue M (Φ y - r) - chi k * τ y := fun y hy => by
    unfold word; rw [hfΦ hy]
  have hΦc : Continuous fun t : ℝ => Φ t := P.cont.comp_continuous Complex.continuous_ofReal ofReal_Hbar
  have o1 := P.opn
  have o2 := P.sdp
  have o3 := P.otp
  have houter : ∀ A B t : ℝ, t ∈ Ioo A B → (∀ u ∈ Ioo A B, u < 0 ∨ ot < u) → t ∉ exc Φ sd ot r b →
      Tendsto (word (localCoord f) τ (chi k) M) (𝓝[H] (t : ℂ)) (𝓝 (b.value ((Φ t).re - r))) := fun A B t htAB hsd ht => by
    obtain ⟨h1, h2, h3⟩ := exc_real P ht (hsd t htAB)
    have him : ∀ u ∈ Ioo A B, (Φ u).im = 0 := fun u hu => (hsd u hu).elim (fun h => (P.realL u h.le).1) fun h => (P.realR u h.le).1
    have hoff : (((Φ t).re - r : ℝ) : ℂ) ∉ c.finiteTrace := fun h4 => by
      rcases (hr.mem_trace _).1 h4 with h5 | h5 | ⟨s, hs, h5⟩
      · have h6 : 0 < z.im := hz
        rw [← h5, Complex.ofReal_im] at h6; exact lt_irrefl _ h6
      · have h6 : (Φ t).re - r = x := by exact_mod_cast h5
        exact h2 (by rw [← h6]; ring)
      · have h6 : 0 < (N43_1Fin.pos hWin z γ s).im := (path_of_fine hr.fine).maps hs
        rw [← h5, Complex.ofReal_im] at h6; exact lt_irrefl _ h6
    have hl1 := hP.line _ h3 hoff
    have hFt : Tendsto (fun y => Φ y - r) (𝓝[H] (t : ℂ)) (𝓝[H] (((Φ t).re - r : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [show (((Φ t).re - r : ℝ) : ℂ) = Φ t - r by rw [Complex.ofReal_sub, ← h1]]
        exact ((hC.near.cont t (by simp)).mono_left (nhdsWithin_mono _ fun w (hw : 0 < w.im) => le_of_lt hw)).sub_const _
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have := (shift_H (-r)).2 (hup hy)
        push_cast at this; rwa [← sub_eq_add_neg] at this
    have hl2 := (Rst.outer hC.near hup hΛ him).2 t htAB
    have h5 := (hl1.comp hFt).sub (hl2.const_mul (chi k))
    rw [mul_zero, sub_zero] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hw0 y hy, hdiag y hy]; rfl
  have houter' : ∀ A B t : ℝ, t ∈ Ioo A B → (∀ u ∈ Ioo A B, u < 0 ∨ ot < u) → t ∉ exc Φ sd ot r b →
      ∃ v : ℝ, ∀ᶠ y : ℝ in 𝓝 t, Tendsto (word (localCoord f) τ (chi k) M) (𝓝[H] (y : ℂ)) (𝓝 v) := fun A B t htAB hsd ht => by
    refine ⟨b.value ((Φ t).re - r), ?_⟩
    obtain ⟨-, -, h3⟩ := exc_real P ht (hsd t htAB)
    have h4 : Tendsto (fun y : ℝ => (Φ y).re - r) (𝓝 t) (𝓝 ((Φ t).re - r)) :=
      ((Complex.continuous_re.comp hΦc).sub continuous_const).tendsto t
    filter_upwards [h4.eventually (hb _ h3), isOpen_Ioo.mem_nhds htAB, (Finset.finite_toSet (exc Φ sd ot r b)).isClosed.isOpen_compl.mem_nhds ht]
      with y a1 a2 a3
    rw [← a1]; exact houter A B y a2 hsd a3
  have hside : ∀ (d : Side) (t : ℝ), t ∈ sideInt l d →
      ∃ v : ℝ, ∀ᶠ y : ℝ in 𝓝 t, Tendsto (word (localCoord f) τ (chi k) M) (𝓝[H] (y : ℂ)) (𝓝 v) := fun d t ht => by
    obtain ⟨n, hn⟩ := Rst.side_all hk hC hr' hΛ hconf.2.mapsTo hbk d 0
    refine ⟨d.select (-lam k) (lam k) - n * (2 * π * chi k) - π / 2 * chi k, ?_⟩
    have ho : IsOpen (sideInt l d) := by cases d <;> exact isOpen_Ioo
    filter_upwards [ho.mem_nhds ht] with y hy
    refine ((hn y hy).2.sub_const (π / 2 * chi k)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [hw0 v hv, hdiag v hv]
    show hvalue M (Φ v - r) + π / 2 * chi k - chi k * τ v - π / 2 * chi k = _
    ring
  obtain ⟨b', hb', hbe⟩ := word_of_limits (χ := chi k) (Rst.isOpen_off c) hM hg hV hF hα (exc Φ sd ot r b) fun t ht => by
    have ht0 : t ≠ 0 := fun h => ht (Finset.mem_union_left _ (by simp [h]))
    have hts : t ≠ sd := fun h => ht (Finset.mem_union_left _ (by simp [h]))
    have htt : t ≠ ot := fun h => ht (Finset.mem_union_left _ (by simp [h]))
    rcases lt_or_gt_of_ne ht0 with h1 | h1
    · exact houter' (t - 1) 0 t ⟨by linarith, h1⟩ (fun u hu => .inl hu.2) ht
    rcases lt_or_gt_of_ne hts with h2 | h2
    · exact hside .right t ⟨h1, h2⟩
    rcases lt_or_gt_of_ne htt with h3 | h3
    · exact hside .left t ⟨h2, h3⟩
    · exact houter' ot (t + 1) t ⟨h3, by linarith⟩ (fun u hu => .inr hu.1) ht
  exact ⟨f, τ, b', hext, hα, hb', hbe⟩

end IGBlueprint.Lib.N43_5Fin
