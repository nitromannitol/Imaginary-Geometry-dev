import IGBlueprint.Lib.N77_5FinPrdFlwWix
import IGBlueprint.Lib.N77_5FinPrdFlwCrv
import IGBlueprint.Lib.N77_5FinPrdCor
import IGBlueprint.Lib.N29_13FinGap

/-!
# 77.5, the law given the first path: two lifts on a common stub

`wclock`: the piece of a lift between two parameters, on its canonical clock. `Same a a' κ u₀ u₁ v₀ v₁`: the line `a'` between `v₀`
and `v₁` is the line `a` between `u₀` and `u₁` on the clock `κ`. `same_of`: this holds, after a shift of the sheet, when the two pieces
show the same curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin

local notation "𝕀" => unitInterval

/-- The piece of the path between two parameters of the lift. -/
def piece (b : Passage) (u v : ℝ) : Curve := Curve.ofFun fun s => gg b (u + (v - u) * s)

variable {a a' b : Passage} {X X' Y : Curve} {u₀ u₁ v₀ v₁ : ℝ}

theorem aff_mem {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {s : ℝ} (hs : s ∈ 𝕀) : u + (v - u) * s ∈ 𝕀 :=
  ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

theorem gg_cont (h : b.lifts Y) : ContinuousOn (gg b) 𝕀 := N77_2Fin.exp_arc_cont (pl' h.1)

/-- **A piece on its canonical clock.** -/
theorem wclock (h : b.lifts Y) (h0 : 0 ≤ u₀) (h01 : u₀ < u₁) (h1 : u₁ ≤ 1) :
    ∃ E : 𝕀 ≃ₜ 𝕀, StrictMono E ∧ StrictMono E.symm ∧ E 0 = 0 ∧ E 1 = 1 ∧ ∀ s : 𝕀, (piece b u₀ u₁).run (E s) = gg b (u₀ + (u₁ - u₀) * s) := by
  have hc : Continuous fun s : 𝕀 => gg b (u₀ + (u₁ - u₀) * s) :=
    (gg_cont h).comp_continuous (by fun_prop) fun s => aff_mem h0 h01.le h1 s.2
  have e : piece b u₀ u₁ = Curve.ofRaw ⟨_, hc⟩ := N1_2.ofFun_eq_ofRaw fun s => rfl
  have hd := sub_pos.2 h01
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := N30_1RawClock.exists_raw_clock (p := ⟨_, hc⟩) fun u v huv => by
    have huv' : (u:ℝ) < v := huv
    obtain ⟨x, hx, hne⟩ := gg_move h (u := u₀ + (u₁ - u₀) * u) (v := u₀ + (u₁ - u₀) * v) (aff_mem h0 h01.le h1 u.2).1
      (aff_mem h0 h01.le h1 v.2).2 (by nlinarith)
    have k1 : (u:ℝ) ≤ (x - u₀) / (u₁ - u₀) := by rw [le_div_iff₀ hd]; linarith [hx.1]
    have k2 : (x - u₀) / (u₁ - u₀) ≤ v := by rw [div_le_iff₀ hd]; linarith [hx.2]
    refine ⟨⟨(x - u₀) / (u₁ - u₀), u.2.1.trans k1, k2.trans v.2.2⟩, ⟨k1, k2⟩, ?_⟩
    show gg b (u₀ + (u₁ - u₀) * ((x - u₀) / (u₁ - u₀))) ≠ _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact hne
  exact ⟨E, h1, h2, h3, h4, fun s => by rw [e]; exact h5 s⟩

/-- The line `a'` between `v₀` and `v₁` is the line `a` between `u₀` and `u₁`, on the clock `κ`. -/
structure Same (a a' : Passage) (κ : ℝ → ℝ) (u₀ u₁ v₀ v₁ : ℝ) : Prop where
  mono : StrictMonoOn κ (Icc u₀ u₁)
  maps : MapsTo κ (Icc u₀ u₁) (Icc v₀ v₁)
  surj : SurjOn κ (Icc u₀ u₁) (Icc v₀ v₁)
  first : κ u₀ = v₀
  last : κ u₁ = v₁
  arc : ∀ u ∈ Icc u₀ u₁, lineArc a'.pos (κ u) = lineArc a.pos u

/-- **Two pieces which show the same curve are the same piece on another clock.** -/
theorem same_clock (h : a.lifts X) (h' : a'.lifts X') (h0 : 0 ≤ u₀) (h01 : u₀ < u₁) (h1 : u₁ ≤ 1) (k0 : 0 ≤ v₀) (k01 : v₀ < v₁) (k1 : v₁ ≤ 1)
    (e : piece a u₀ u₁ = piece a' v₀ v₁) : ∃ κ : ℝ → ℝ, Continuous κ ∧ StrictMonoOn κ (Icc u₀ u₁) ∧ MapsTo κ (Icc u₀ u₁) (Icc v₀ v₁) ∧
      SurjOn κ (Icc u₀ u₁) (Icc v₀ v₁) ∧ κ u₀ = v₀ ∧ κ u₁ = v₁ ∧ ∀ u ∈ Icc u₀ u₁, gg a' (κ u) = gg a u := by
  obtain ⟨E, E1, E2, E3, E4, E5⟩ := wclock h h0 h01 h1
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := wclock h' k0 k01 k1
  have hd := sub_pos.2 h01
  have kd := sub_pos.2 k01
  have F3' : F.symm 0 = 0 := F.symm_apply_eq.2 F3.symm
  have F4' : F.symm 1 = 1 := F.symm_apply_eq.2 F4.symm
  have hm : ∀ u ∈ Icc u₀ u₁, (u - u₀) / (u₁ - u₀) ∈ 𝕀 := fun u hu =>
    ⟨div_nonneg (by linarith [hu.1]) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩
  let m : ℝ → 𝕀 := fun u => projIcc 0 1 zero_le_one ((u - u₀) / (u₁ - u₀))
  have hmv : ∀ u ∈ Icc u₀ u₁, ((m u : 𝕀) : ℝ) = (u - u₀) / (u₁ - u₀) := fun u hu => by
    show ((projIcc 0 1 zero_le_one _ : 𝕀) : ℝ) = _
    rw [projIcc_of_mem _ (hm u hu)]
  have hback : ∀ u ∈ Icc u₀ u₁, u₀ + (u₁ - u₀) * (m u : ℝ) = u := fun u hu => by rw [hmv u hu, mul_div_cancel₀ _ hd.ne']; ring
  have m0 : m u₀ = 0 := Subtype.ext (by rw [hmv _ ⟨le_rfl, h01.le⟩]; simp)
  have m1 : m u₁ = 1 := Subtype.ext (by rw [hmv _ ⟨h01.le, le_rfl⟩, div_self hd.ne']; rfl)
  have hmm : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc u₀ u₁, u < v → m u < m v := fun u hu v hv huv => by
    show ((m u : 𝕀) : ℝ) < m v
    rw [hmv u hu, hmv v hv]; exact div_lt_div_of_pos_right (by linarith) hd
  refine ⟨fun u => v₀ + (v₁ - v₀) * (F.symm (E (m u)) : ℝ), by fun_prop, fun u hu v hv huv => ?_, fun u hu => ?_, fun v hv => ?_, ?_, ?_, fun u hu => ?_⟩
  · have : ((F.symm (E (m u)) : 𝕀) : ℝ) < F.symm (E (m v)) := F2 (E1 (hmm u hu v hv huv))
    dsimp only; nlinarith
  · have := (F.symm (E (m u))).2
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  · let r : 𝕀 := ⟨(v - v₀) / (v₁ - v₀), div_nonneg (by linarith [hv.1]) kd.le, (div_le_one kd).2 (by linarith [hv.2])⟩
    let q : 𝕀 := E.symm (F r)
    have hq : u₀ + (u₁ - u₀) * (q : ℝ) ∈ Icc u₀ u₁ := ⟨by nlinarith [q.2.1], by nlinarith [q.2.2]⟩
    refine ⟨_, hq, ?_⟩
    have : m (u₀ + (u₁ - u₀) * (q : ℝ)) = q := Subtype.ext (by rw [hmv _ hq, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne'])
    dsimp only
    rw [this]
    show v₀ + (v₁ - v₀) * ((F.symm (E (E.symm (F r))) : 𝕀) : ℝ) = v
    rw [E.apply_symm_apply, F.symm_apply_apply]
    show v₀ + (v₁ - v₀) * ((v - v₀) / (v₁ - v₀)) = v
    rw [mul_div_cancel₀ _ kd.ne']; ring
  · dsimp only; rw [m0, E3, F3']; simp
  · dsimp only; rw [m1, E4, F4']; simp
  · have := F5 (F.symm (E (m u)))
    rw [F.apply_symm_apply, ← e, E5, hback u hu] at this
    exact this.symm

theorem gg_in (b : Passage) {u : ℝ} (hu : u ∈ 𝕀) : u ∈ Ioo (0:ℝ) 1 ∨ (u = 0 ∧ gg b u = pt 0) ∨ (u = 1 ∧ gg b u = pole) := by
  rcases Icc_cases hu with rfl | rfl | h
  · exact .inr (.inl ⟨rfl, gg_zero⟩)
  · exact .inr (.inr ⟨rfl, gg_one⟩)
  · exact .inl h

/-- The two ends and the inside are seen on the path. -/
theorem gg_type {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) (e : gg a' v = gg a u) :
    (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ (u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1) := by
  have q : pt 0 ≠ pole := OnePoint.coe_ne_infty _
  rcases gg_in a hu with h | ⟨h, k⟩ | ⟨h, k⟩ <;> rcases gg_in a' hv with h' | ⟨h', k'⟩ | ⟨h', k'⟩
  · exact .inr (.inr ⟨h, h'⟩)
  · rw [k', gg_mid h] at e; exact absurd (OnePoint.coe_injective e).symm (Complex.exp_ne_zero _)
  · rw [k', gg_mid h] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
  · rw [k, gg_mid h'] at e; exact absurd (OnePoint.coe_injective e) (Complex.exp_ne_zero _)
  · exact .inl ⟨h, h'⟩
  · rw [k, k'] at e; exact absurd e.symm q
  · rw [k, gg_mid h'] at e; exact absurd e (OnePoint.coe_ne_infty _)
  · rw [k, k'] at e; exact absurd e q
  · exact .inr (.inl ⟨h, h'⟩)

/-- **The same piece on one sheet.** -/
theorem same_of (h : a.lifts X) (h' : a'.lifts X') (h0 : 0 ≤ u₀) (h01 : u₀ < u₁) (h1 : u₁ ≤ 1) (k0 : 0 ≤ v₀) (k01 : v₀ < v₁) (k1 : v₁ ≤ 1)
    (e : piece a u₀ u₁ = piece a' v₀ v₁) : ∃ (n : ℤ) (κ : ℝ → ℝ), Same (a.translate n) a' κ u₀ u₁ v₀ v₁ := by
  obtain ⟨κ, c, m, mp, sj, e0, e1, hg⟩ := same_clock h h' h0 h01 h1 k0 k01 k1 e
  have hI : ∀ u ∈ Icc u₀ u₁, u ∈ 𝕀 := fun u hu => ⟨h0.trans hu.1, hu.2.trans h1⟩
  have hI' : ∀ u ∈ Icc v₀ v₁, u ∈ 𝕀 := fun u hu => ⟨k0.trans hu.1, hu.2.trans k1⟩
  set J := Icc u₀ u₁ ∩ Ioo (0:ℝ) 1
  have hJ : IsPreconnected J := (ordConnected_Icc.inter ordConnected_Ioo).isPreconnected
  have hκ : ∀ u ∈ J, κ u ∈ Ioo (0:ℝ) 1 := fun u hu => by
    rcases gg_type (hI u hu.1) (hI' _ (mp hu.1)) (hg u hu.1) with h | h | h
    · exact absurd hu.2.1 (by rw [h.1]; exact lt_irrefl _)
    · exact absurd hu.2.2 (by rw [h.1]; exact lt_irrefl _)
    · exact h.2
  have hex : ∀ u ∈ J, ∃ n : ℤ, a'.pos (lt (κ u)) = deck n (a.pos (lt u)) := fun u hu => by
    have := hg u hu.1
    rw [gg_mid (hκ u hu), gg_mid hu.2] at this
    exact deck_of_exp (OnePoint.coe_injective this)
  have hcon : ∃ n : ℤ, ∀ u ∈ J, a'.pos (lt (κ u)) = deck n (a.pos (lt u)) := by
    choose! ν hν using hex
    have hT : 0 < fullTurn := by unfold fullTurn; positivity
    have hf : ContinuousOn (fun u => ((a'.pos (lt (κ u))).im - (a.pos (lt u)).im) / fullTurn) J := by
      have q1 : ContinuousOn (fun u => a'.pos (lt (κ u))) J := (pl' h'.1).cont.comp_continuousOn (N77_5Second.lt_continuousOn.comp c.continuousOn hκ)
      have q2 : ContinuousOn (fun u => a.pos (lt u)) J := (pl' h.1).cont.comp_continuousOn (N77_5Second.lt_continuousOn.mono inter_subset_right)
      exact ((Complex.continuous_im.comp_continuousOn q1).sub (Complex.continuous_im.comp_continuousOn q2)).div_const _
    have hv : ∀ u ∈ J, ((a'.pos (lt (κ u))).im - (a.pos (lt u)).im) / fullTurn = ν u := fun u hu => by
      rw [hν u hu, div_eq_iff hT.ne']
      simp [deck, mul_comm]
    have hmem : (u₀ + u₁) / 2 ∈ J := ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine ⟨ν ((u₀ + u₁) / 2), fun u hu => ?_⟩
    have hcn : ContinuousOn ν J := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff]
      exact hf.congr fun u hu => (hv u hu).symm
    rw [hν u hu, hJ.constant hcn hu hmem]
  obtain ⟨n, hn⟩ := hcon
  refine ⟨n, κ, m, mp, sj, e0, e1, fun u hu => ?_⟩
  rcases gg_type (hI u hu) (hI' _ (mp hu)) (hg u hu) with h | h | h
  · rw [h.2, h.1, lineArc_zero, lineArc_zero]
  · rw [h.2, h.1, lineArc_one, lineArc_one]
  · rw [lineArc_mid h.2, lineArc_mid h.1, hn u ⟨hu, h.1⟩]; rfl

end IGBlueprint.Lib.N77_5FinPrd.Flw
