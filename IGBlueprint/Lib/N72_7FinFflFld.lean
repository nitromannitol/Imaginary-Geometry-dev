import IGBlueprint.Lib.N72_7FinFflRea
import IGBlueprint.Lib.N44_2FinFrm
import IGBlueprint.Lib.N63_6FinAct
import IGBlueprint.Lib.N63_3FinCov
import IGBlueprint.Lib.N40_1FinSeq

/-!
# Node 72.7, `FlowStep`: the field

Both charts of `Tre` give the same map of the half-plane, `Mc e κ ∘ unzip' = unzip ∘ Mc e' κ'`, and the same additive term (`Tre.arg`): both terms are
continuous arguments of its derivative, and they agree near the real point which goes to `2e`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq zip_lift)
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd)

variable {v v' : Word} {a a' : Stage} {e κ e' κ' k : ℝ} {T T' : ℝ≥0}

theorem lift_mc (he : e ≠ 0) (hκ : 0 < κ) : Lift H (Mc e κ) (fun z => targetArgument e (κ * z)) :=
  N6_4Fin.lift_congr (N63_6Fin.lift_scale hκ (N60_1Fin.target_hol he) (N44_2Fin.targ_lift he)) fun z hz => (loc_tm hκ hz).symm

theorem conf_mc (he : e ≠ 0) (hκ : 0 < κ) : Conf (Mc e κ) :=
  ⟨Mc_diff hκ, fun _ hz _ hw h => Mc_inj he hκ (ne_H hκ hz) (ne_H hκ hw) h, fun _ hz => Mc_H he hκ hz⟩

theorem Tre.comm (h : Tre v v' a a' e κ T T' e' κ') {z : ℂ} (hz : z ∈ H) : Mc e κ (a'.unzip T' z) = a.unzip T (Mc e' κ' z) := by
  have h1 := h.ch (pt z) (subset_closure ⟨z, hz, rfl⟩)
  have h2 : a'.unzip T' z ∈ H := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.o'.cut.cont h.o'.cut.zero h.o'.cut.pos.le hz).1
  rw [h.o'.cut.inv z hz, mv_H h.pk' hz, h.o.cut.inv _ (Mc_H h.pe'.ne' h.pk' hz)] at h1
  exact OnePoint.coe_injective ((mv_H h.hκ h2).symm.trans h1)

/-- The argument near a negative number. -/
theorem targ_lim (he : 0 < e) {ι : Type} {l : Filter ι} {f : ι → ℂ} {x : ℝ} (hf : Tendsto f l (𝓝 (x : ℂ))) (hi : ∀ᶠ i in l, 0 ≤ (f i).im) (hx : e + κ * x < 0) (hκ : 0 < κ) :
    Tendsto (fun i => targetArgument e (κ * f i)) l (𝓝 (-2 * π)) := by
  have h1 : Tendsto (fun i => (κ : ℂ) * f i + e) l (𝓝[{z : ℂ | 0 ≤ z.im}] (((e + κ * x : ℝ)) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hi.mono fun i hi => ?_⟩
    · have := (hf.const_mul (κ : ℂ)).add_const (e : ℂ)
      rwa [show (κ : ℂ) * x + e = ((e + κ * x : ℝ) : ℂ) by push_cast; ring] at this
    · show 0 ≤ ((κ : ℂ) * f i + e).im
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_nonneg hκ.le hi
  have h2 := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := ((e + κ * x : ℝ) : ℂ)) (by simpa using hx) (Complex.ofReal_im _)).tendsto.comp h1
  rw [Complex.arg_ofReal_of_neg hx] at h2
  refine (h2.const_mul (-2)).congr fun i => ?_
  unfold targetArgument
  rw [ite_eq_right (not_lt.2 he.le), sub_zero]; rfl

/-- **The additive terms agree.** -/
theorem Tre.arg (h : Tre v v' a a' e κ T T' e' κ') (hr : Reg v a) (hr' : Reg v' a') (hl : (T : ℝ≥0∞) ≤ a.life) (hl' : (T' : ℝ≥0∞) ≤ a'.life) {z : ℂ} (hz : z ∈ H) :
    targetArgument e (κ * a'.unzip T' z) + -(logDerivFwd (dr a') T' (a'.unzip T' z)).im =
      -(logDerivFwd (dr a) T (a.unzip T (Mc e' κ' z))).im + targetArgument e' (κ' * z) := by
  have he := h.he
  have hκ := h.hκ
  have C := h.o.cut
  have C' := h.o'.cut
  have hm' : MapsTo (zipMap a' T') H H := fun w hw => by
    rw [zip_eq hr' hl' hw]; exact (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull C'.cont C'.zero C'.pos.le hw).1
  have dz : ∀ {w : Word} {b : Stage} {S : ℝ≥0}, Reg w b → (S : ℝ≥0∞) ≤ b.life → DifferentiableOn ℂ (zipMap b S) H := fun hb hS =>
    (hb.unzip hS).2.1.congr fun z hz => zip_eq hb hS hz
  have hA := N6_4Fin.lift_comp QuantumZipper.isOpen_H (Mc_diff hκ) (dz hr' hl') hm' (lift_mc he.ne' hκ) (zip_lift hr' hl')
  have hB := N6_4Fin.lift_comp QuantumZipper.isOpen_H (dz hr hl) (Mc_diff h.pk') (fun w hw => Mc_H h.pe'.ne' h.pk' hw) (zip_lift hr hl) (lift_mc h.pe'.ne' h.pk')
  have hE : EqOn (zipMap a T ∘ Mc e' κ') (Mc e κ ∘ zipMap a' T') H := fun w hw => by
    show zipMap a T (Mc e' κ' w) = Mc e κ (zipMap a' T' w)
    rw [zip_eq hr' hl' hw, zip_eq hr hl (Mc_H h.pe'.ne' h.pk' hw), h.comm hw]
  obtain ⟨m, hm⟩ := N63_3Fin.lift_turns hA (N6_4Fin.lift_congr hB hE.symm)
  have hmz : ∀ z ∈ H, targetArgument e (κ * a'.unzip T' z) + -(logDerivFwd (dr a') T' (a'.unzip T' z)).im =
      -(logDerivFwd (dr a) T (a.unzip T (Mc e' κ' z))).im + targetArgument e' (κ' * z) + m * (2 * π) := fun z hz => by
    have h1 := hm z hz
    rwa [zip_eq hr' hl' hz] at h1
  rw [hmz z hz]
  -- the limit at the real point which goes to `2e`
  set x₀ : ℝ := -(2 * e / κ) with hx₀
  have e0 : e + κ * x₀ = -e := by rw [hx₀]; field_simp; ring
  have a2 : Al (dr a') T' x₀ := h.al' (by rw [e0]; linarith)
  have a1 : Al (dr a) T (mr e κ x₀) := h.al_mr a2 (by rw [e0]; exact neg_ne_zero.2 he.ne')
  obtain ⟨u, hu⟩ := id a1
  obtain ⟨u', hu'⟩ := id a2
  have := Cut.neBot_H x₀
  have hd := C'.ev_dom a2
  have hin : ∀ᶠ w in 𝓝[H] (x₀ : ℂ), w ∈ H := self_mem_nhdsWithin
  have t1 : Tendsto (fun w : ℂ => w) (𝓝[H] (x₀ : ℂ)) (𝓝 (x₀ : ℂ)) := nhdsWithin_le_nhds
  have l1 := targ_lim he t1 (hin.mono fun w hw => (show 0 < w.im from hw).le) (by rw [e0]; linarith) hκ
  have l2 := InteractingSLE.Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real C'.cont C'.pos.le hu'
  have t2 : Tendsto (Mc e κ) (𝓝[H] (x₀ : ℂ)) (𝓝[H] ((mr e κ x₀ : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hin.mono fun w hw => Mc_H he.ne' hκ hw⟩
    rw [mr_coe]
    exact (Mc_deriv (ne_ofReal (by rw [e0]; exact neg_ne_zero.2 he.ne'))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have l3 := (InteractingSLE.Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real C.cont C.pos.le hu).comp t2
  have t3 := (InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive C'.cont C'.pos.le hu').tendsto.mono_left (nhdsWithin_le_nhds (s := H))
  rw [C'.img_real a2] at t3
  have hdH : ∀ᶠ w in 𝓝[H] (x₀ : ℂ), fwdMap (dr a') T' w ∈ H := hd.mono fun w hw => QuantumZipper.FwdHolo.mapsTo_fwdMap C'.cont C'.pos.le hw
  have l4 := targ_lim h.pe' t3 (hdH.mono fun w hw => (show 0 < (fwdMap (dr a') T' w).im from hw).le)
    ((h.sgn a2).2.1 (by rw [e0]; linarith)) h.pk'
  have l5 : Tendsto (fun _ : ℂ => (m : ℝ) * (2 * π)) (𝓝[H] (x₀ : ℂ)) (𝓝 (-2 * π + -0 - (-0 + -2 * π))) := by
    refine ((l1.add l2.neg).sub (l3.neg.add l4)).congr' ?_
    filter_upwards [hd, hdH] with w hw hwH
    have h1 := hmz _ hwH
    have h2 : a'.unzip T' (fwdMap (dr a') T' w) = w := QuantumZipper.RS.fwdMapInv_fwdMap C'.cont C'.zero C'.pos.le hw
    rw [← h.comm hwH, h2] at h1
    simp only [Function.comp_apply]
    linarith
  have h6 := tendsto_nhds_unique l5 tendsto_const_nhds
  linarith

/-- **The field.** -/
theorem Tre.field (h : Tre v v' a a' e κ T T' e' κ') (hr : Reg v a) (hr' : Reg v' a') (hl : (T : ℝ≥0∞) ≤ a.life) (hl' : (T' : ℝ≥0∞) ≤ a'.life) (g : HField) :
    a'.active k (tf e κ k g) T' = tf e' κ' k (a.active k g T) := by
  have ct : ∀ {e κ : ℝ}, e ≠ 0 → 0 < κ → ContinuousOn (fun z : ℂ => -(chi k) * targetArgument e (κ * z)) H := fun he hκ => continuousOn_const.mul (lift_mc he hκ).1
  have e1 : ∀ {e κ : ℝ} (g : HField), 0 < κ → tf e κ k g = pullAdd hWin (Mc e κ) (fun z => -(chi k) * targetArgument e (κ * z)) g := fun g hκ =>
    N42_1Fin.pullAdd_congr (fun z hz => loc_tm hκ hz) (fun z hz => rfl) g
  rw [e1 g h.hκ, e1 _ h.pk', N40_1Fin.active_eq, N40_1Fin.active_eq,
    (conf_mc h.he.ne' h.hκ).pullAdd_comp (N40_1Fin.conf_unzip hr' hl') (ct h.he.ne' h.hκ) (N40_1Fin.cont_ad hr' T') g,
    (N40_1Fin.conf_unzip hr hl).pullAdd_comp (conf_mc h.pe'.ne' h.pk') (N40_1Fin.cont_ad hr T) (ct h.pe'.ne' h.pk') g]
  refine N42_1Fin.pullAdd_congr (fun z hz => h.comm hz) (fun z hz => ?_) g
  have h1 := h.arg hr hr' hl hl' hz
  show -(chi k) * targetArgument e (κ * a'.unzip T' z) + chi k * (logDerivFwd (dr a') T' (a'.unzip T' z)).im =
    chi k * (logDerivFwd (dr a) T (a.unzip T (Mc e' κ' z))).im + -(chi k) * targetArgument e' (κ' * z)
  linear_combination (-(chi k)) * h1

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
