import IGBlueprint.Lib.N66_1FinRCel

/-!
# Node 66.1, `ReadStep`: the argument at a line piece

`sec_flat`: the secant of two points of a line piece of the bank. `turn_flat`: where a side chart of the bank has real points on a line piece, its argument tends to zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin

variable {u : ℂ} {s : Side} {J : Curve} {a : ℝ → ℝ → ℝ} {t v p q o T ρ : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {κ : ℝ → ℝ}

/-- **The secant of two points of a line piece** which goes away from zero. -/
theorem sec_flat (B : Bnk u J a) (ht : 0 ≤ t) (htv : t < v) (hv : v < 1) (hp : value (J.run t) = (p : ℂ)) (hq : value (J.run v) = (q : ℂ)) (hs : 0 < s.sign * q)
    (hpq : 0 < s.sign * (q - p)) : a t v = s.select π 0 := by
  have h0v : 0 < v := ht.trans_lt htv
  have hvI : v ∈ Ico (0 : ℝ) 1 := ⟨h0v.le, hv⟩
  have hI : ∀ r ∈ Icc 0 t, ((r, v) : ℝ × ℝ).1 ∈ Ico (0 : ℝ) 1 ∧ ((r, v) : ℝ × ℝ).2 ∈ Ico (0 : ℝ) 1 ∧ ((r, v) : ℝ × ℝ).1 < ((r, v) : ℝ × ℝ).2 := fun r hr =>
    ⟨⟨hr.1, (hr.2.trans_lt htv).trans hv⟩, hvI, hr.2.trans_lt htv⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp at hs
  set D : ℝ → ℂ := fun r => (q : ℂ) - (cp J a).pos r with hD
  have hA : ∀ r ∈ Icc 0 t, ArgOf (a r v) (D r) := fun r hr => by
    have := B.sec.1.2 (r, v) (hI r hr)
    show ArgOf (a r v) ((q : ℂ) - value (J.run r))
    rw [← hq]; exact this
  have hDim : ∀ r ∈ Icc 0 t, (D r).im ≤ 0 := fun r hr => by
    have h1 : J.run r ∈ closure half := B.sub ⟨r, ⟨hr.1, ((hr.2.trans_lt htv).trans hv).le⟩, rfl⟩
    rw [← B.pt (hI r hr).1] at h1
    have h2 : 0 ≤ ((cp J a).pos r).im := N9_4Fin.mem_shut.1 h1
    show ((q : ℂ) - (cp J a).pos r).im ≤ 0
    rw [Complex.sub_im, Complex.ofReal_im]; linarith
  have hslit : ∀ r ∈ Icc 0 t, Complex.I * D r ∈ Complex.slitPlane := fun r hr => by
    have h1 := hDim r hr
    have h2 := (hA r hr).1
    rw [Complex.mem_slitPlane_iff]
    rcases h1.lt_or_eq with h3 | h3
    · left; simp; exact h3
    · right
      intro h4
      refine h2 (Complex.ext ?_ (by simpa using h3))
      simpa using h4
  have hac : ContinuousOn (fun r => a r v + π / 2) (Icc 0 t) :=
    (B.sec.1.1.comp (f := fun r : ℝ => (r, v)) (by fun_prop) fun r hr => hI r hr).add continuousOn_const
  have hDc : ContinuousOn D (Icc 0 t) := continuousOn_const.sub (B.pos_cont.mono fun r hr => (hI r hr).1)
  have hargc : ContinuousOn (fun r => Complex.arg (Complex.I * D r)) (Icc 0 t) := fun r hr =>
    (Complex.continuousAt_arg (hslit r hr)).comp_continuousWithinAt (f := fun r => Complex.I * D r) ((continuousOn_const.mul hDc) r hr)
  have hIa : ArgOf (π / 2) Complex.I := by have := N27_3Fin.argOf_arg Complex.I_ne_zero; rwa [Complex.arg_I] at this
  have h1 := N4_1Gap.lifts_sub_const (a := fun r => a r v + π / 2) (b := fun r => Complex.arg (Complex.I * D r)) (v := fun r => Complex.I * D r) isPreconnected_Icc hac hargc
    (fun r hr => ⟨by rw [add_comm]; exact N27_3Fin.argOf_mul hIa (hA r hr), N27_3Fin.argOf_arg (mul_ne_zero Complex.I_ne_zero (hA r hr).1)⟩)
    (x := t) (y := 0) ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
  have hD0 : D 0 = (q : ℂ) := by
    show (q : ℂ) - value (J.run 0) = _
    rw [B.zero]; show (q : ℂ) - 0 = _; rw [sub_zero]
  have hDt : D t = (((q - p) / q : ℝ) : ℂ) * D 0 := by
    rw [hD0]
    show (q : ℂ) - value (J.run t) = _
    rw [hp, ← Complex.ofReal_mul, div_mul_cancel₀ _ hq0, Complex.ofReal_sub]
  have hpos : 0 < (q - p) / q := by
    cases s <;> simp only [Side.sign] at hs hpq
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have h2 : Complex.arg (Complex.I * D t) = Complex.arg (Complex.I * D 0) := by
    rw [hDt, mul_left_comm]; exact Complex.arg_real_mul _ hpos
  have h3 : a t v = a 0 v := by rw [h2] at h1; linarith
  rw [h3, B.sec.2 v ⟨h0v, hv⟩, hq]
  cases s with
  | left => exact Complex.arg_ofReal_of_neg (by simp only [Side.sign] at hs; linarith)
  | right => exact Complex.arg_ofReal_of_nonneg (by simp only [Side.sign] at hs; linarith)

/-- **The argument of a side chart at a line piece.** -/
theorem turn_flat (B : Bnk u J a) (S : SideChart (reoff (cp J a) o) s.opp T ρ Φ L α κ) (hm : MapsTo Φ (halfDisk ρ) H) (hα : Lift (halfDisk ρ) Φ α)
    (hre : ∀ x ∈ Ioo (-ρ) ρ, (Φ (x : ℝ)).im = 0) (hsd : ∀ x ∈ Ioo (-ρ) ρ, 0 < s.sign * (Φ (x : ℝ)).re)
    (hg : ∀ x ∈ Ioo (-ρ) ρ, ∀ y ∈ Ioo (-ρ) ρ, κ x < κ y → a (κ x) (κ y) = L x y + s.select π 0) :
    Tendsto α (𝓝[halfDisk ρ] ((0 : ℝ) : ℂ)) (𝓝 0) := by
  have hρ := S.pos
  obtain ⟨G, δ, n, hδ, hδr, hG, hGl, hGd, hGF, key⟩ := wall_core plate_id hρ S.cont S.diff (S.inj.mono half_base) (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hm hz, rfl⟩)
    (fun x hx => by rintro ⟨z, hz, e⟩; have h1 : 0 < z.im := hz; rw [show z = Φ x from e, hre x hx] at h1; exact lt_irrefl _ h1) hα
  have hsub : ∀ x ∈ Ioo (-δ) δ, x ∈ Ioo (-ρ) ρ := fun x hx => ⟨by linarith [hx.1], hx.2.trans_le hδr⟩
  have hbb : base δ ⊆ ball ((0 : ℝ) : ℂ) δ := by rw [base_ball]; exact inter_subset_left
  have hR : ∀ {x : ℝ}, x ∈ Ioo (-δ) δ → (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := fun {x} hx => hbb (mem_base hx)
  -- the pair lift of the germ
  have hcz : cis (-0) = 1 := by unfold cis; simp
  obtain ⟨hN, hNd⟩ := N27_4Fin.local_lift (W := G) isOpen_ball (convex_ball ((0 : ℝ) : ℂ) δ) hG.diff (β := 0) (fun z hz => by rw [hcz, one_mul]; exact hGd z hz)
  simp only [hcz, one_mul, zero_add] at hN hNd
  have hM : PairLift (base δ) Φ (fun z w => (N27_4Fin.quot G z w).arg) := by
    have h1 := N27_4Fin.PairLift.mono' hN hbb
    exact ⟨h1.1, fun z hz w hw hzw => by have := h1.2 z hz w hw hzw; rwa [show G z = Φ z from hGF z hz, show G w = Φ w from hGF w hw] at this⟩
  have hL' : PairLift (base δ) Φ L := N27_4Fin.PairLift.mono' S.pair (base_mono' hδr)
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have h2δ : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hne2 : ((0 : ℝ) : ℂ) ≠ ((δ / 2 : ℝ) : ℂ) := fun h => by have := Complex.ofReal_injective h; linarith
  have hval : ∀ x ∈ Ioo (-δ) δ, Φ (x : ℝ) = (((Φ (x : ℝ)).re : ℝ) : ℂ) := fun x hx => Complex.ext (by simp) (by simp [hre x (hsub x hx)])
  have hlt : (Φ ((0 : ℝ) : ℂ)).re < (Φ ((δ / 2 : ℝ) : ℂ)).re := by
    have hmono := N59_2Fin.strictMono_re hG hGd
    rw [zero_sub, zero_add] at hmono
    have := hmono h0δ h2δ (show (0 : ℝ) < δ / 2 by positivity)
    dsimp only at this
    rwa [show G ((0 : ℝ) : ℂ) = Φ _ from hGF _ (mem_base h0δ), show G ((δ / 2 : ℝ) : ℂ) = Φ _ from hGF _ (mem_base h2δ)] at this
  have hM0 : (N27_4Fin.quot G ((0 : ℝ) : ℂ) ((δ / 2 : ℝ) : ℂ)).arg = 0 := by
    have h7 : N27_4Fin.quot G ((0 : ℝ) : ℂ) ((δ / 2 : ℝ) : ℂ) = ((((Φ ((δ / 2 : ℝ) : ℂ)).re - (Φ ((0 : ℝ) : ℂ)).re) / (δ / 2 - 0) : ℝ) : ℂ) := by
      have h8 : (((Φ ((δ / 2 : ℝ) : ℂ)).re - (Φ ((0 : ℝ) : ℂ)).re : ℝ) : ℂ) = Φ ((δ / 2 : ℝ) : ℂ) - Φ ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_sub, ← hval 0 h0δ, ← hval _ h2δ]
      rw [Complex.ofReal_div (_ - _) (_ - _), h8, Complex.ofReal_sub (δ / 2) 0]
      unfold N27_4Fin.quot
      rw [show G ((0 : ℝ) : ℂ) = Φ _ from hGF _ (mem_base h0δ), show G ((δ / 2 : ℝ) : ℂ) = Φ _ from hGF _ (mem_base h2δ)]
    rw [h7]
    exact Complex.arg_ofReal_of_nonneg (div_nonneg (sub_nonneg.2 hlt.le) (by linarith))
  -- the secants of the bank
  have hmem : ∀ x ∈ Ioo (-δ) δ, κ x ∈ Ioo (0 : ℝ) 1 ∧ value (J.run (κ x)) = (((Φ (x : ℝ)).re : ℝ) : ℂ) := fun x hx => by
    obtain ⟨h1, h2⟩ := S.mem x (hsub x hx)
    exact ⟨h1, by rw [← hval x hx, h2]; rfl⟩
  have hL0 : L ((0 : ℝ) : ℂ) ((δ / 2 : ℝ) : ℂ) = 0 := by
    obtain ⟨m1, e1⟩ := hmem 0 h0δ
    obtain ⟨m2, e2⟩ := hmem _ h2δ
    have hκ := S.mono (hsub 0 h0δ) (hsub _ h2δ) (show (0 : ℝ) < δ / 2 by positivity)
    have s1 := hsd 0 (hsub 0 h0δ)
    have s2 := hsd _ (hsub _ h2δ)
    cases s with
    | left =>
      have hκ' : κ (δ / 2) < κ 0 := by simp only [Side.opp, Side.sign] at hκ; linarith
      have h1 := sec_flat (s := .left) B m2.1.le hκ' m1.2 e2 e1 s1 (by simp only [Side.sign]; linarith)
      have h2 := hg _ (hsub _ h2δ) _ (hsub _ h0δ) hκ'
      have h3 := (S.pair.2 _ (mem_base (hsub _ h2δ)) _ (mem_base (hsub _ h0δ)) hne2.symm).2
      rw [h1] at h2; linarith
    | right =>
      have hκ' : κ 0 < κ (δ / 2) := by simp only [Side.opp, Side.sign] at hκ; linarith
      have h1 := sec_flat (s := .right) B m1.1.le hκ' m2.2 e1 e2 s2 (by simp only [Side.sign]; linarith)
      have h2 := hg _ (hsub _ h0δ) _ (hsub _ h2δ) hκ'
      rw [h1] at h2; linarith
  have hαG : ∀ z ∈ halfDisk δ, α z = Complex.arg (deriv G z) := fun z hz => by
    refine tendsto_nhds_unique (S.diag z (half_mono hδr hz)) ((hNd z (hbb (half_base hz))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((half_open δ).mem_nhds hz)] with w hw hwb
    have := pair_base hδ hL' hM (half_base hz) (half_base hwb) (Ne.symm hw) (mem_base h0δ) (mem_base h2δ) hne2
    rw [hL0, hM0] at this
    linarith
  have hball : halfDisk δ ∈ 𝓝[halfDisk ρ] ((0 : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds ((0 : ℝ) : ℂ) hδ)] with z hz hz'
    exact ⟨hz.1, by rwa [Complex.ofReal_zero] at hz'⟩
  refine (arg_lim (V := halfDisk ρ) hδ hG hGd).congr' ?_
  filter_upwards [hball] with z hz using (hαG z hz).symm

end IGBlueprint.Lib.N66_1Fin
