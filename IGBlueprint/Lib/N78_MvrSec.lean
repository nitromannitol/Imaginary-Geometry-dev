import IGBlueprint.Lib.N78_MvrVal

/-!
# Node 78.1, one seed line alone: the argument of the secants of a chart

`Sec f s t A Λ`: a continuous argument of the secants of a chart, on pairs of points of the half-plane and of the interval `(s, t)`, which is the given
argument `A` of `f'` on the diagonal. `sec_near`: near a point of a bank it is the argument of the ray, with the integer of `Dg`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mvr

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times bk_sub Loc Ar)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm Disk exists_disk Z_ne arg_diag arg_pair slope_lim ar_lim real_ball)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {f gL ζ : ℂ → ℂ} {Z T : ℝ → ℝ} {e : PlaneRay} {q s t a b x₀ : ℝ} {d : Side} {r : ℝ → ℝ} {A : ℂ → ℝ}
  {Λ : ℂ × ℂ → ℝ}

/-- The half-plane with the interval. -/
def cl (s t : ℝ) : Set ℂ := QH ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t

theorem cl_real {x : ℝ} (hx : x ∈ Ioo s t) : (x : ℂ) ∈ cl s t := Or.inr ⟨x, hx, rfl⟩
theorem cl_im {w : ℂ} (hw : w ∈ cl s t) : 0 ≤ w.im := by
  rcases hw with h | ⟨x, -, rfl⟩
  · exact le_of_lt h
  · simp

/-- Pairs at which the secant has a direction. -/
def Dm (f : ℂ → ℂ) (s t : ℝ) : Set (ℂ × ℂ) := {p | p ∈ QH ×ˢ QH ∨ (p.1 ∈ cl s t ∧ p.2 ∈ cl s t ∧ f p.1 ≠ f p.2)}

theorem dm_symm {u v : ℂ} (h : (u, v) ∈ Dm f s t) : (v, u) ∈ Dm f s t := by
  rcases h with h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩

structure Sec (f : ℂ → ℂ) (s t : ℝ) (A : ℂ → ℝ) (Λ : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn Λ (Dm f s t)
  arg : ∀ p ∈ Dm f s t, ArgOf (Λ p) (dslope f p.1 p.2)
  diag : ∀ y ∈ QH, Λ (y, y) = A y

theorem Cht.ds_ne (h : Cht z γ f s t) {p : ℂ × ℂ} (hp : p ∈ Dm f s t) : dslope f p.1 p.2 ≠ 0 := by
  rcases hp with hp | hp
  · exact N29_5Fin.dslope_ne_zero H_open h.diff h.inj hp.1 hp.2
  · have hne : p.2 ≠ p.1 := fun h0 => hp.2.2 (by rw [h0])
    rw [dslope_of_ne _ hne, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm hp.2.2)) (sub_ne_zero.2 hne)

theorem Cht.ds_cont (h : Cht z γ f s t) : ContinuousOn (fun p : ℂ × ℂ => dslope f p.1 p.2) (Dm f s t) := by
  rintro p (hp | hp)
  · exact ((N29_5Fin.continuousOn_dslope H_open h.diff).continuousAt ((H_open.prod H_open).mem_nhds hp)).continuousWithinAt
  · have hne : p.2 ≠ p.1 := fun h0 => hp.2.2 (by rw [h0])
    have hsub : Dm f s t ⊆ cl s t ×ˢ cl s t := by
      rintro q (hq | hq)
      · exact ⟨Or.inl hq.1, Or.inl hq.2⟩
      · exact ⟨hq.1, hq.2.1⟩
    have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => (f q.2 - f q.1) / (q.2 - q.1)) (Dm f s t) p := by
      refine ContinuousWithinAt.div ?_ ?_ (sub_ne_zero.2 hne)
      · exact (((h.cont p.2 hp.2.1).comp continuousWithinAt_snd (fun q hq => (hsub hq).2)).sub
          ((h.cont p.1 hp.1).comp continuousWithinAt_fst (fun q hq => (hsub hq).1)))
      · exact (continuous_snd.sub continuous_fst).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ ?_
    · have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.2 ≠ q.1 :=
        (continuous_snd.sub continuous_fst).continuousAt.eventually_ne (sub_ne_zero.2 hne) |>.mono
          fun q hq => sub_ne_zero.1 hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with q hq
      rw [dslope_of_ne _ hq, slope_def_field]
    · rw [dslope_of_ne _ hne, slope_def_field]

/-- **The argument of the secants.** -/
theorem exists_sec (h : Cht z γ f s t) (hA : Lift QH f A) : ∃ Λ, Sec f s t A Λ := by
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (N29_7Fin.convex_H.prod N29_7Fin.convex_H) (H_open.prod H_open)
    (N29_7Fin.H_nonempty.prod N29_7Fin.H_nonempty) (N29_5Fin.continuousOn_dslope H_open h.diff)
    (fun p hp => h.ds_ne (Or.inl hp))
  have hcl : Dm f s t ⊆ closure (QH ×ˢ QH) := by
    rintro p (hp | hp)
    · exact subset_closure hp
    · rw [closure_prod_eq]; exact ⟨H_mem_closure (cl_im hp.1), H_mem_closure (cl_im hp.2.1)⟩
  obtain ⟨m, hmc, hme, -⟩ := N29_5Fin.extend_log (ℓ := ℓ) (fun p hp => Or.inl hp) hcl
    h.ds_cont (fun p hp => h.ds_ne hp) hℓ he (by
      intro b _ U hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨ball b ε, ball_mem_nhds b hε, hεU,
        ((convex_ball b ε).inter (N29_7Fin.convex_H.prod N29_7Fin.convex_H)).isPreconnected⟩)
  have hma : ∀ p ∈ Dm f s t, ArgOf (m p).im (dslope f p.1 p.2) := by
    intro p hp
    rw [← hme _ hp]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hmi : ContinuousOn (fun p => (m p).im) (Dm f s t) := Complex.continuous_im.comp_continuousOn hmc
  obtain ⟨j, hj⟩ := arg_const (S := QH) N29_7Fin.convex_H.isPreconnected (x := fun y => (m (y, y)).im) (y := A) (z := deriv f)
    (hmi.comp (f := fun y : ℂ => (y, y)) (by fun_prop) fun y hy => Or.inl ⟨hy, hy⟩) hA.1
    (fun y hy => by simpa only [dslope_same] using hma (y, y) (Or.inl ⟨hy, hy⟩)) hA.2
  refine ⟨fun p => (m p).im - j * (2 * π), hmi.sub continuousOn_const, fun p hp => ?_, fun y hy => by
    show (m (y, y)).im - _ = _
    rw [hj y hy]; ring⟩
  have := N27_3Fin.argOf_add_turn (hma p hp) (-j)
  convert this using 1
  unfold fullTurn; push_cast; ring

theorem Sec.symm (hL : Sec f s t A Λ) {u v : ℂ} (hu : u ∈ cl s t) (hv : v ∈ cl s t) (hf : f u ≠ f v) : Λ (u, v) = Λ (v, u) := by
  have hc : ContinuousOn (fun p : ℂ × ℂ => Λ (p.2, p.1)) (Dm f s t) := hL.cont.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop) fun p hp => dm_symm hp
  have hds : ∀ p : ℂ × ℂ, dslope f p.1 p.2 = dslope f p.2 p.1 := fun p => by
    by_cases h0 : p.2 = p.1
    · rw [h0]
    · rw [dslope_of_ne _ h0, dslope_of_ne _ (Ne.symm h0), slope_def_field, slope_def_field, ← neg_sub (f p.2), ← neg_sub p.2, neg_div_neg_eq]
  have hsub : QH ×ˢ QH ⊆ Dm f s t := fun p hp => Or.inl hp
  have hcl : Dm f s t ⊆ closure (QH ×ˢ QH) := by
    rintro p (hp | hp)
    · exact subset_closure hp
    · rw [closure_prod_eq]; exact ⟨H_mem_closure (cl_im hp.1), H_mem_closure (cl_im hp.2.1)⟩
  have hpre : IsPreconnected (Dm f s t) := (N29_7Fin.convex_H.prod N29_7Fin.convex_H).isPreconnected.subset_closure hsub hcl
  obtain ⟨j, hj⟩ := arg_const hpre hL.cont hc hL.arg fun p hp => by
    rw [hds p]; exact hL.arg (p.2, p.1) (dm_symm hp)
  have h1 := hj (I, I) (Or.inl ⟨by show 0 < I.im; simp, by show 0 < I.im; simp⟩)
  have h2 := hj (u, v) (Or.inr ⟨hu, hv, hf⟩)
  simp only at h1 h2
  have h3 : (j : ℝ) * (2 * π) = 0 := by linarith
  rw [h2, h3, add_zero]

/-- **The integer of the secants near a point of a bank** (`N43_3Fin.Rst.local_arg`): for real pairs, and the same on the diagonal. -/
theorem sec_near (hL : Sec f s t A Λ) (he : Fine e) (h : Frm f z e q a b gL ζ Z) (hs : Ioo a b ⊆ Ioo s t) {t₀ ρ δ : ℝ} (hLo : Loc d e q (Z t₀) ρ T)
    (hD : Disk a b ζ Z t₀ ρ δ) : ∃ n : ℤ,
      (∀ u ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ v ∈ Ioo (t₀ - δ) (t₀ + δ), u ≠ v →
        Λ ((u : ℂ), (v : ℂ)) = Ar e q (Z t₀) ((Z u - Z t₀ : ℝ) : ℂ) ((Z v - Z t₀ : ℝ) : ℂ) + n * (2 * π)) ∧
      ∀ y ∈ QH ∩ ball (t₀ : ℂ) δ, Dg A e q gL ζ n y := by
  set B : Set ℂ := QH ∩ ball (t₀ : ℂ) δ with hB
  have hBH : B ⊆ QH := inter_subset_left
  -- interior pairs
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ p ∈ B ×ˢ B,
      Λ p = Ar e q (Z t₀) (ζ p.1 - Z t₀) (ζ p.2 - Z t₀) + (dslope ζ p.1 p.2).arg + n * (2 * π) := by
    have hconv : Convex ℝ (B ×ˢ B) := (N29_7Fin.convex_H.inter (convex_ball _ _)).prod (N29_7Fin.convex_H.inter (convex_ball _ _))
    have hAc : ContinuousOn (fun p : ℂ × ℂ => Ar e q (Z t₀) (ζ p.1 - Z t₀) (ζ p.2 - Z t₀)) (B ×ˢ B) := by
      refine (hLo.ar_cont he).comp (f := fun p : ℂ × ℂ => (ζ p.1 - Z t₀, ζ p.2 - Z t₀)) ?_ fun p hp =>
        ⟨N27_1Fin.half_hdk (hD.into _ hp.1), N27_1Fin.half_hdk (hD.into _ hp.2), fun _ => (hD.into _ hp.1).1⟩
      exact ((h.zd.continuousOn.comp continuousOn_fst fun p hp => hBH hp.1).sub continuousOn_const).prodMk
        ((h.zd.continuousOn.comp continuousOn_snd fun p hp => hBH hp.2).sub continuousOn_const)
    have hzc : ContinuousOn (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (B ×ˢ B) :=
      (N29_5Fin.continuousOn_dslope H_open h.zd).mono (prod_mono hBH hBH)
    have hzac : ContinuousOn (fun p : ℂ × ℂ => (dslope ζ p.1 p.2).arg) (B ×ˢ B) := fun p hp =>
      ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope ζ p.1 p.2) (x := p)
        (Complex.continuousAt_arg (Or.inl (hD.slope p hp))) (hzc p hp)
    refine arg_const hconv.isPreconnected (x := Λ)
      (y := fun p => Ar e q (Z t₀) (ζ p.1 - Z t₀) (ζ p.2 - Z t₀) + (dslope ζ p.1 p.2).arg)
      (z := fun p => dslope f p.1 p.2) (hL.cont.mono fun p hp => Or.inl ⟨hBH hp.1, hBH hp.2⟩) (hAc.add hzac)
      (fun p hp => hL.arg p (Or.inl ⟨hBH hp.1, hBH hp.2⟩)) fun p hp => ?_
    by_cases hpp : p.2 = p.1
    · have h1 := arg_diag he h hD hp.1
      rw [hpp, dslope_same, dslope_same]; exact h1
    · exact arg_pair he h hLo hD hp.1 hp.2 hpp
  refine ⟨n, fun u hu v hv huv => ?_, fun y hy => ?_⟩
  · set L : Filter (ℂ × ℂ) := 𝓝[B ×ˢ B] ((u : ℂ), (v : ℂ)) with hLf
    have hBcl : ∀ u ∈ Ioo (t₀ - δ) (t₀ + δ), (u : ℂ) ∈ closure B := fun u hu => by
      rw [hB, inter_comm]
      exact isOpen_ball.inter_closure ⟨real_ball.2 hu, H_mem_closure (by simp)⟩
    have hne : L.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_prod_eq]; exact ⟨hBcl u hu, hBcl v hv⟩)
    obtain ⟨m1, m2⟩ := hD.sub u hu
    obtain ⟨m1', m2'⟩ := hD.sub v hv
    have hfst : Tendsto (fun p : ℂ × ℂ => ζ p.1) L (𝓝 (Z u : ℂ)) := (h.edge.lim u m1).comp
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with p hp using hBH hp.1⟩)
    have hsnd : Tendsto (fun p : ℂ × ℂ => ζ p.2) L (𝓝 (Z v : ℂ)) := (h.edge.lim v m1').comp
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with p hp using hBH hp.2⟩)
    obtain ⟨hyT, hFne⟩ := Z_ne he h hLo hD hu hv huv
    have hTq : ((u : ℂ), (v : ℂ)) ∈ Dm f s t := Or.inr ⟨cl_real (hs m1), cl_real (hs m1'), hFne⟩
    have l1 : Tendsto Λ L (𝓝 (Λ ((u : ℂ), (v : ℂ)))) :=
      (hL.cont _ hTq).mono_left (nhdsWithin_mono _ fun p hp => Or.inl ⟨hBH hp.1, hBH hp.2⟩)
    have l2 := ar_lim he hLo hD hfst hsnd m2 m2' hyT self_mem_nhdsWithin
    have l4 := (l2.add (slope_lim h hD hu hv huv hfst hsnd nhdsWithin_le_nhds)).add_const ((n : ℝ) * (2 * π))
    rw [add_zero] at l4
    refine tendsto_nhds_unique l1 (l4.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp using (hn p hp).symm
  · have h5 := hn (y, y) ⟨hy, hy⟩
    simp only [dslope_same] at h5
    unfold Dg
    rw [← hL.diag y hy.1, h5]
    unfold Ar
    rw [add_sub_cancel, N27_1Q5.expTurn_self, h.eq y hy.1]

end IGBlueprint.Lib.N78_Mvr
