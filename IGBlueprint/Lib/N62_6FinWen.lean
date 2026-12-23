import IGBlueprint.Lib.N62_6FinWkn
import IGBlueprint.Lib.N62_6FinWix
import IGBlueprint.Lib.N62_6FinWcm

/-!
# Node 62.6: the arrival from the west

`west_sample`: one good sample gives the arrival. `westStepX`: the step `WestStepX`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ b : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {T : Rec × ℝ → ℝ} {i : Idx} {U : Set (Word × (Curve × HField))} {E : Set (Word × (Stage × HField))} {d₀ : ℕ → ℂ} {f : Rec → ℕ → ℝ} {e : Rec → ℝ}
  {h g : HField}

/-- A rational ball around `x`. -/
theorem rat_ball {y m s : ℝ} {ε : ℝ} (hε : 0 < ε) (hq : |y - m| + 2 * ε ≤ s) :
    ∃ q ε₁ : ℚ, 0 < (ε₁:ℝ) ∧ closedBall (q:ℝ) ε₁ ⊆ ball m s ∧ closedBall (y:ℂ) ε ⊆ ball ((q:ℝ):ℂ) ε₁ := by
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show y < y + ε/4 by linarith)
  obtain ⟨ε₁, e1, e2⟩ := exists_rat_btwn (show 5/4 * ε < 3/2 * ε by linarith)
  refine ⟨q, ε₁, by linarith, fun u hu => ?_, fun w hw => ?_⟩
  · rw [mem_closedBall, Real.dist_eq] at hu
    rw [mem_ball, Real.dist_eq]
    have h1 := abs_sub_le u q m
    have h2 := abs_sub_le (q:ℝ) y m
    rw [abs_of_pos (show 0 < (q:ℝ) - y by linarith)] at h2
    linarith
  · rw [mem_closedBall_iff_norm] at hw
    rw [mem_ball_iff_norm]
    have h1 := norm_sub_le_norm_sub_add_norm_sub w (y:ℂ) ((q:ℝ):ℂ)
    rw [← Complex.ofReal_sub y, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm y, abs_of_pos (show 0 < (q:ℝ) - y by linarith)] at h1
    linarith

/-- **One good sample.** -/
theorem west_sample (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hU : Marked k U) (hT : Inv G ρ p x T) (hh : h ∈ G) (hlo : Loc d Φ p x .left i (ρ h)) (Ev : Env k θ (eaPhi k θ b i.1) d z E U d₀ i h)
    (hg : restrictField (capW (i.2.2.2/2)) g = cFld k θ p .left (i.2.2.2/2) (ρ h, Z h))
    (hr : (h, g) ∈ Runs Φ k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) ρ p x T (fun v => d.line k v (eaPhi k θ b i.1)) i)
    (hL : (h, g) ∈ Lies k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) ρ p x T)
    (hM : ∀ v : ℚ, (h, g) ∈ Mks k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) U ρ p T v) (hv : d.value (x (ρ h)) = d.value i.2.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℚ, (⟨k,θ,d,z,h⟩ : Arrival).x - ε < v ∧ ∃ E ρ' t₀ t₁ τ, West ⟨k,θ,d,z,h⟩ b (f (⟨k,θ,d,z,h⟩ : Arrival).record) v
      (WSt k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) ρ p T f e v (h, g)) E ρ' t₀ t₁ τ ∧ Passes ⟨k,θ,d,z,h⟩ b v τ := by
  have hla := N9_5Fin.lam_pos hk.1
  have hchi : chi k ≠ 0 := (N65_1Fin.chi_pos hk).ne'
  have hxx : (⟨k,θ,d,z,h⟩ : Arrival).x = x (ρ h) := hR.land _ hh
  have hidx : (⟨k,θ,d,z,h⟩ : Arrival).index = i.1 := (congrArg (fun r : Rec => r.2.1) (hR.record _ hh)).trans hlo.idx
  obtain ⟨n1, -⟩ := ea_heights (b := b) (θ := θ) (d := d) (z := z) (h := h) hk.1 hchi hidx (hxx.symm ▸ hv)
  have hcs : (⟨k,θ,d,z,h⟩ : Arrival).cornerShift .right = -lam k - arriveHeight k i.1 .right := by
    rw [← hidx]; show -(1:ℝ) * lam k - _ = _; rw [neg_one_mul]
  have hroom : 0 < (i.2.2.1 - |x (ρ h) - i.2.1|) / 2 := by
    have h1 := hlo.land
    rw [mem_ball, Real.dist_eq] at h1; linarith
  obtain ⟨ε', e1, e2⟩ := exists_rat_btwn (lt_min hε hroom)
  have e3 := e2.trans_le (min_le_left _ _)
  have e4 := e2.trans_le (min_le_right _ _)
  have hεq : |x (ρ h) - i.2.1| + 2 * ε' ≤ i.2.2.1 := by linarith
  obtain ⟨R', r1, r2⟩ := exists_adm hR hΦ hh e1 (2 / (i.2.2.2 : ℝ))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt e1
  obtain ⟨M, hMR⟩ := exists_nat_ge ((R':ℝ) + 1)
  obtain ⟨v, ⟨v1, v2⟩, v3⟩ := hL M n
  have v1 : x (ρ h) - 1 / ((n:ℝ) + 1) < v := v1
  have v2 : (v:ℝ) < x (ρ h) := v2
  have v3 : crv k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) p T v (ρ h, g) ∈ Far (xi p T v (ρ h)) M := v3
  have far : crv k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) p T v (ρ h, g) ∈ Far (xi p T v (ρ h)) (R' + 1) :=
    fun q hq => Or.imp_right (fun h1 => hMR.trans h1) (v3 hq)
  obtain ⟨m1, m2, m3⟩ := mks_iff hU (hM v)
  have m1 : (sampleStage (k, wrd k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) p T v (ρ h),
    fldU k (eaPhi k θ b i.1) p T v (ρ h, g))).path = crv k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) p T v (ρ h, g) := m1
  have run := hr v R' ε' r1 e1 v2 hεq r2 far
  obtain ⟨q, ε₁, b1, b2, b3⟩ := rat_ball e1 hεq
  obtain ⟨F, Ho⟩ := Ev.host q ε₁ b1 b2
  have hvJ : (v:ℝ) ∈ ball (i.2.1 : ℝ) i.2.2.1 := by
    rw [mem_ball, Real.dist_eq]
    have h1 := abs_sub_le (v:ℝ) (x (ρ h)) i.2.1
    rw [abs_sub_comm (v:ℝ) (x (ρ h)), abs_of_pos (show 0 < x (ρ h) - v by linarith)] at h1
    linarith
  refine ⟨v, by rw [hxx]; linarith, ?_⟩
  refine west_close (φ := eaPhi k θ b i.1) (l := wallH k θ i.1 .left + period k) (c₀ := d.value i.2.1) (T := T) (F := F) hk.1 hR hh hlo hg r1 hΦ r2 e1 hεq Ho isOpen_ball b3 hvJ v2
    (xi_pos (p := p) (T := T) v (ρ h)) (xi_val hT hh v2).1 (fun u hu => ((hT h hh).2 u hu).2) rfl (fldU_eq _ _ _) m2 (fun n => ⟨n + 1, ?_⟩) m3 (m1 ▸ far) (fun s hs => ?_) ?_ ?_ ?_
    (wall_height hchi b i.1)
  · show wpr p T f v (ρ h) n = _
    rw [hR.record h hh]; rfl
  · have h1 := run s hs
    have h2 : place Φ k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) p T v s (ρ h, g) =
        pt (westF p (ρ h) ((xi p T v (ρ h) : ℂ) + value ((crv k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) p T v (ρ h, g)).run s))) := by
      obtain ⟨e, -, -, S⟩ := rec_slit hR hh
      refine congrArg pt (hΦ _ _ _ _ _ S _ ?_)
      have h3 : 0 ≤ (value ((crv k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) p T v (ρ h, g)).run s)).im := by
        have h4 := run_upper m3 ⟨hs.1, hs.2.le⟩
        rw [show ((sampleStage _).path.run (s:ℝ)) = _ from congrArg (fun c : Curve => c.run (s:ℝ)) m1] at h4
        generalize (crv k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) p T v (ρ h, g)).run s = q at h4 ⊢
        induction q using OnePoint.rec with
        | infty => exact le_rfl
        | coe w => exact N10_8Fin.mem_closed.1 h4
      rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h3
    rw [h2] at h1
    rw [show (WSt k (eaPhi k θ b i.1) (wallH k θ i.1 .left + period k) (d.value i.2.1) ρ p T f e v (h, g)).X.path = _ from m1]
    exact h1
  · rw [hcs]; rfl
  · rw [hcs, eaPhi_chi hchi]; ring
  · rw [n1]; field_simp; ring

/-- **The arrival from the west.** -/
theorem westStepX {k : ℝ} (hk : k ∈ Ioo (2:ℝ) 4) : WestStepX k := by
  intro d z θ b f hd hz hb hfm a
  have hfl : flowing k := ⟨by linarith [hk.1], hk.2⟩
  have hla := N9_5Fin.lam_pos hfl.1
  have hchi : chi k ≠ 0 := (N65_1Fin.chi_pos hfl).ne'
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  obtain ⟨G, ρ, p, x, t, Z, hR⟩ := exists_read (θ := θ) hk hd hz
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_chart
  obtain ⟨T, hTm, hT⟩ := exists_inv hR hΦm hΦ
  obtain ⟨U, u1, u2, u3⟩ := N65_1Fin.exists_mark hfl
  have hU : Marked k U := ⟨u1, u2, u3⟩
  obtain ⟨d₀, hd₀⟩ := N28_2Fin.exists_dense_seeds hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  obtain ⟨E, -, hEc, -, hE⟩ := hold_all hfl
  obtain ⟨e, he⟩ := exists_code
  let I : Type := {i : Idx // |d.value i.2.1 + eaPhi k θ b i.1 * chi k| < lam k ∧ Disjoint (ball (i.2.1 : ℝ) i.2.2.1) (d.changes : Set ℝ)}
  have hEnv : ∀ i : I, ∀ᵐ h ∂d.law, Env k θ (eaPhi k θ b i.1.1) d z E U d₀ i.1 h := fun i => ae_env hfl hd hz hU hd₀ i.2.1 hE i.2.2
  have main := fun i : I => west_kernel (E := E) hfl hR hd hΦm hΦ hU hd₀ hEc hTm hT hfm he (i := i.1) (φ := eaPhi k θ b i.1.1) rfl
    (by rw [wall_height hchi]; linarith) i.2.1 (hEnv i)
  choose K k1 k2 k3 using main
  refine ⟨I, inferInstance, K, _, k1, k2, ?_⟩
  filter_upwards [hR.full, ae_all_iff.2 hEnv, ae_all_iff.2 k3] with h hfull hEv hk3 f1 f2 f3
  have hG : h ∈ G := hfull f1
  have hxx : (⟨k,θ,d,z,h⟩ : Arrival).x = x (ρ h) := hR.land _ hG
  obtain ⟨i, hloc⟩ := exists_idxW hR hΦ hG (hxx ▸ f1.2)
  have hidx : (⟨k,θ,d,z,h⟩ : Arrival).index = i.1 := (congrArg (fun r : Rec => r.2.1) (hR.record _ hG)).trans hloc.idx
  have hval : d.value (x (ρ h)) = d.value i.2.1 := N43_2Fin.value_const hd hloc.flat hloc.land
  obtain ⟨e1, -⟩ := ea_heights (b := b) (θ := θ) (d := d) (z := z) (h := h) hfl.1 hchi hidx (hxx.symm ▸ hval)
  have hlow : low ⟨k,θ,d,z,h⟩ b < avoid k := low_lt (a := ⟨k,θ,d,z,h⟩) hfl f2 hb
  have hf3 : -2 < low ⟨k,θ,d,z,h⟩ b := f3
  have hn : |d.value i.2.1 + eaPhi k θ b i.1 * chi k| < lam k := by rw [e1, abs_lt]; constructor <;> nlinarith
  refine ⟨⟨i, hn, hloc.flat⟩, ?_⟩
  filter_upwards [hk3 ⟨i, hn, hloc.flat⟩ ⟨hG, hloc⟩] with g hg ε hε
  exact west_sample hfl hR hΦ hU hT hG hloc (hEv ⟨i, hn, hloc.flat⟩) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hval hε

end IGBlueprint.Lib.N62_6Fin
