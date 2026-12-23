import IGBlueprint.Lib.N72_4FinFlaCht
import IGBlueprint.Lib.N65_1FinSam

/-!
# Node 72.4, part 1 of `Merge` (`FlatStep`): a line in a chart is the line of the flat field

`Setup`: a window `V` in the half disc `hb z R`, the field `f` in it, which is `G` moved by `z`, and the field `G'` in the coordinate `Θ`.
`two_charts`: the window has two symmetric charts, one for `G'` and one for `G` seen from the start `y`, and the two fields are equal in them.
`ln_lk`: so the curve `E` of a line runs along the line of `G` from `y`, moved by `z`, until the time `s₁`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_4Fin.Mg.Fla

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Sym lft hd)
open IGBlueprint.Lib.N65_1Fin (MarkSet rn rn_mem rn_mono rn_sub)
open IGBlueprint.Lib.N62_6Fin (Lk run_c)

variable {k z R y : ℝ} {V : Window} {J : Set ℝ} {f : Fld (hb z R)} {G G' : HField} {Θ : ℂ → ℂ} {θ : ℂ → ℝ} {K : ℂ → ℂ}

theorem pts_cap (R : ℝ) : points (hCap R) = halfDisk R := N5_2Fin.points_hCap R

theorem mv_eq (χ y : ℝ) (g : HField) : moveField hWin (y:ℂ) 0 g = coordField hWin (fun w : ℂ => w + (y:ℂ)) (fun _ => 0) χ g := by
  unfold moveField coordField; simp only [mul_zero]

theorem add_im_real (w : ℂ) (y : ℝ) : (w + (y:ℂ)).im = w.im := by simp

/-- **The window has two symmetric charts, and the two fields are equal in them.** -/
theorem two_charts (C : Crd k J (restrictField V f) Θ θ G') (hV : points V ⊆ points (hb z R))
    (hf : restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f)
    (h0 : Θ ((y + z : ℝ) : ℂ) = 0) (hK : Kh V J (y + z) K) :
    ∃ L₁ θ₁ L₂ θ₂, Sym L₁ θ₁ ∧ Sym L₂ θ₂ ∧ (∀ u ∈ Bd, K u = L₁ u + ((y + z : ℝ) : ℂ)) ∧ (∀ u ∈ Bd, Θ (K u) = L₂ u) ∧
      coordField (hCap 1) L₂ (fun u => (θ₂ u).im) (chi k) G' = coordField (hCap 1) L₁ (fun u => (θ₁ u).im) (chi k) (moveField hWin (y:ℂ) 0 G) := by
  have hKH : ∀ {u}, u ∈ halfDisk 1 → 0 < (K u).im := fun hu => C.flt.up (hK.maps hu)
  have hKi : InjOn K (halfDisk 1) := hK.inj.mono half_Bd
  obtain ⟨L₁, θ₁, S₁, e₁⟩ := sym_of_half (F := fun u => K u - ((y + z : ℝ) : ℂ)) (hK.cont.sub continuousOn_const)
    (fun u hu v hv e => hKi hu hv (sub_left_injective e)) (hK.diff.sub_const _)
    (fun u hu => by show 0 < (K u - ((y + z : ℝ) : ℂ)).im; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hKH hu)
    (fun s hs => by obtain ⟨x, -, e⟩ := hK.real hs; rw [e, ← Complex.ofReal_sub, Complex.ofReal_im]) (by rw [hK.zero, sub_self])
  have hKb : MapsTo K Bd (dJ V J) := fun u hu => hK.bd hu
  obtain ⟨L₂, θ₂, S₂, e₂⟩ := sym_of_half (F := Θ ∘ K) (C.cont.comp hK.cont hKb) ((C.inj.comp hK.inj hKb).mono half_Bd)
    (C.diff.comp hK.diff fun u hu => hK.maps hu) (fun u hu => C.maps (hK.maps hu))
    (fun s hs => by obtain ⟨x, hx, e⟩ := hK.real hs; show (Θ (K s)).im = 0; rw [e]; exact C.real x hx) (by show Θ (K 0) = 0; rw [hK.zero, h0])
  have k₁ : ∀ u ∈ Bd, K u = L₁ u + ((y + z : ℝ) : ℂ) := fun u hu => by rw [e₁ hu]; ring
  refine ⟨L₁, θ₁, L₂, θ₂, S₁, S₂, k₁, fun u hu => (e₂ hu).symm, ?_⟩
  have p1 := pts_cap 1
  have hb1 : halfDisk 1 ⊆ ball (0:ℂ) 1 := inter_subset_right
  have c₁ : ContinuousOn (fun u => (θ₁ u).im) (points (hCap 1)) := by rw [p1]; exact S₁.lift.1
  -- the arguments
  have l₁ : Lift (halfDisk 1) K fun u => (θ₁ u).im := by
    have h := S₁.lift
    refine ⟨h.1, fun u hu => ?_⟩
    have e : EqOn K (fun u => L₁ u + ((y + z : ℝ) : ℂ)) (halfDisk 1) := fun u hu => k₁ u (half_Bd hu)
    rw [e.deriv half_open hu, deriv_add_const]; exact h.2 u hu
  have l₂ : Lift (halfDisk 1) (Θ ∘ K) fun u => (θ₂ u).im := sym_lift S₂ (e₂.mono half_Bd)
  have l₃ : Lift (halfDisk 1) (Θ ∘ K) fun u => θ (K u) + (θ₁ u).im :=
    N14_1.lift_comp_on half_open V.2 C.diff hK.diff (fun u hu => hK.maps hu) C.lift l₁
  have hy : y + z ∈ J := by
    obtain ⟨x, hx, e⟩ := hK.real (s := 0) (by norm_num)
    rw [Complex.ofReal_zero, hK.zero] at e
    rwa [Complex.ofReal_injective e]
  have t₃ : Tendsto (fun u => θ (K u) + (θ₁ u).im) (𝓝[halfDisk 1] (0:ℂ)) (𝓝 0) := by
    have h1 : Tendsto K (𝓝[halfDisk 1] (0:ℂ)) (𝓝[points V] ((y + z : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => hK.maps hu⟩
      have := (hK.cont 0 zero_Bd).mono_left (nhdsWithin_mono _ half_Bd)
      rwa [hK.zero] at this
    have h2 := ((C.zero _ hy).comp h1).add (sym_arg0 S₁)
    rwa [add_zero] at h2
  have ea := arg_eq l₃ l₂ t₃ (sym_arg0 S₂)
  -- the fields
  have dK : DifferentiableOn ℂ K (points (hCap 1)) := by rw [p1]; exact hK.diff
  have iK : InjOn K (points (hCap 1)) := by rw [p1]; exact hKi
  have mK : MapsTo K (points (hCap 1)) (points V) := by rw [p1]; exact fun u hu => hK.maps hu
  have dj : DifferentiableOn ℂ (fun u => K u - (z:ℂ)) (points (hCap 1)) := dK.sub_const _
  have ij : InjOn (fun u => K u - (z:ℂ)) (points (hCap 1)) := fun u hu v hv e => iK hu hv (sub_left_injective e)
  have mj : MapsTo (fun u => K u - (z:ℂ)) (points (hCap 1)) (points (hCap R)) := fun u hu => by
    have h := mem_hb.1 (hV (mK hu))
    rw [pts_cap R]
    refine ⟨?_, mem_ball_zero_iff.2 h.2⟩
    show 0 < (K u - (z:ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h.1
  have hRw : hCap R ≤ hWin := fun w hw => by
    have : w ∈ points (hCap R) := hw
    rw [pts_cap R] at this; exact this.1
  have hbm : MapsTo (fun w : ℂ => w + (z:ℂ)) (points (hCap R)) (points (hb z R)) := fun w hw => by
    rw [pts_cap R] at hw
    refine mem_hb.2 ⟨by rw [add_im_real]; exact hw.1, ?_⟩
    rw [add_sub_cancel_right]; exact mem_ball_zero_iff.1 hw.2
  have hf' : restrictField (hCap R) G = coordField (hCap R) (fun w => w + (z : ℂ)) (fun _ => 0) (chi k) f := hf
  have E1 : coordField (hCap 1) L₁ (fun u => (θ₁ u).im) (chi k) (moveField hWin (y:ℂ) 0 G) =
      coordField (hCap 1) (fun u => K u - (z:ℂ)) (fun u => (θ₁ u).im) (chi k) G := by
    rw [mv_eq (chi k)]
    refine N14_1.coordField_comp_on (U := hWin) (V := hWin) (chi k) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) (fun w hw => ?_) continuousOn_const
      (by rw [p1]; exact S₁.hol.mono hb1) (by rw [p1]; exact S₁.inj.mono hb1) (by rw [p1]; exact S₁.maps) c₁ (fun u hu => ?_) (fun _ _ => zero_add _) G
    · show 0 < (w + (y:ℂ)).im
      rw [add_im_real]; exact hw
    · rw [p1] at hu
      show L₁ u + (y:ℂ) = K u - z
      rw [k₁ u (half_Bd hu)]; push_cast; ring
  have E2 := N27_1Fin.coord_cut hRw (chi k) dj ij mj c₁ G
  have E3 : coordField (hCap 1) (fun u => K u - (z:ℂ)) (fun u => (θ₁ u).im) (chi k) (coordField (hCap R) (fun w => w + (z : ℂ)) (fun _ => 0) (chi k) f) =
      coordField (hCap 1) K (fun u => (θ₁ u).im) (chi k) f :=
    N14_1.coordField_comp_on (chi k) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) hbm continuousOn_const dj ij mj c₁
      (fun u _ => sub_add_cancel _ _) (fun _ _ => zero_add _) f
  have E4 := N27_1Fin.coord_cut (show V ≤ hb z R from hV) (chi k) dK iK mK c₁ f
  have E5 : coordField (hCap 1) K (fun u => (θ₁ u).im) (chi k) (coordField V Θ θ (chi k) G') = coordField (hCap 1) L₂ (fun u => (θ₂ u).im) (chi k) G' := by
    refine N14_1.coordField_comp_on (U := hWin) (V := V) (chi k) C.diff (C.inj.mono subset_union_left) C.maps C.lift.1 dK iK mK c₁ (fun u hu => ?_) (fun u hu => ?_) G'
    · rw [p1] at hu; exact (e₂ (half_Bd hu)).symm
    · rw [p1] at hu; exact ea hu
  rw [E1, ← E2, hf', E3, ← E4, C.field, E5]

theorem lft_cont {L θ : ℂ → ℂ} (S : Sym L θ) {A : Set Sph} {r : ℝ} (hr : r < 1) (hA : A ⊆ pt '' hd r) : ContinuousOn (lft L) A := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := hA hp
  have h1 : ContinuousAt L (value (pt u)) := S.hol.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hu.2.trans_lt hr)))
  exact (OnePoint.continuous_coe.continuousAt.comp (h1.comp (N1_1.continuousAt_value u))).continuousWithinAt

/-- **The curve of a line runs along the line of the flat field.** -/
theorem ln_lk {U : TestFamily} (hU : MarkSet k U) {W W' : Word} {D β E : Curve} {s₁ : ℝ} {ω : ℝ → ℝ} (hD : (W, (D, G')) ∈ U)
    (hβ : (W', (β, moveField hWin (y:ℂ) 0 G)) ∈ U) (C : Crd k J (restrictField V f) Θ θ G') (hV : points V ⊆ points (hb z R))
    (hf : restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f)
    (hy : y + z ∈ J) (h0 : Θ ((y + z : ℝ) : ℂ) = 0) (hs : 0 ≤ s₁) (hE : E.run 0 = realPt (y + z)) (hω : ContinuousOn ω (Icc 0 s₁))
    (hωm : StrictMonoOn ω (Icc 0 s₁)) (hω0 : ω 0 = 0)
    (hq : ∀ q ∈ Icc 0 s₁, ω q ∈ Icc (0:ℝ) 1 ∧ ∃ w ∈ dJ V J, E.run q = pt w ∧ D.run (ω q) = pt (Θ w)) :
    ∃ t' ∈ Icc (0:ℝ) 1, Lk E.run (fun s => translate ((y + z : ℝ) : ℂ) (β.run s)) 0 0 s₁ t' := by
  obtain ⟨K, hK⟩ := exists_K C.flt hy
  obtain ⟨L₁, θ₁, L₂, θ₂, S₁, S₂, k₁, k₂, hF⟩ := two_charts C hV hf h0 hK
  set y₀ : ℂ := ((y + z : ℝ) : ℂ) with hy₀
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) s₁ := ⟨le_rfl, hs⟩
  have i1 : s₁ ∈ Icc (0:ℝ) s₁ := ⟨hs, le_rfl⟩
  have hω1 := (hq s₁ i1).1
  -- the points of the line in the chart
  have pq : ∀ q ∈ Icc 0 s₁, ∃ u ∈ Bd, E.run q = pt (L₁ u + y₀) ∧ D.run (ω q) = pt (L₂ u) := fun q hq' => by
    obtain ⟨-, w, hw, a1, a2⟩ := hq q hq'
    obtain ⟨u, hu, rfl⟩ := hK.surj hw
    exact ⟨u, hu, by rw [a1, k₁ u hu], by rw [a2, k₂ u hu]⟩
  have surjω : ∀ a ∈ Icc 0 (ω s₁), ∃ q ∈ Icc 0 s₁, ω q = a := fun a ha =>
    intermediate_value_Icc hs hω (by rw [hω0]; exact ha)
  have i₁ : ∀ u ∈ ball (0:ℂ) 1, ∀ v ∈ ball (0:ℂ) 1, L₁ u + y₀ = L₁ v + y₀ → u = v := fun u hu v hv e => S₁.inj hu hv (add_right_cancel e)
  -- a smaller disc
  obtain ⟨n, hn⟩ : ∃ n, E.run '' Icc 0 s₁ ⊆ pt '' ((fun u => L₁ u + y₀) '' ball 0 (rn n)) := by
    refine (isCompact_Icc.image (run_c E)).elim_directed_cover (fun n => pt '' ((fun u => L₁ u + y₀) '' ball 0 (rn n)))
      (fun n => OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball ((S₁.hol.mono (rn_sub n)).add_const _)
        fun u hu v hv e => i₁ u (rn_sub n hu) v (rn_sub n hv) e)) (fun p hp => ?_)
      (Monotone.directed_le fun n m hnm => image_mono (image_mono (ball_subset_ball (rn_mono hnm))))
    obtain ⟨q, hq', rfl⟩ := hp
    obtain ⟨u, hu, a1, -⟩ := pq q hq'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hu.2)
    refine mem_iUnion.2 ⟨n, _, ⟨u, mem_ball_zero_iff.2 ?_, rfl⟩, a1.symm⟩
    have : 1/((n:ℝ)+2) ≤ 1/((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    unfold rn; linarith
  have hr := rn_mem n
  have pr : ∀ q ∈ Icc 0 s₁, ∃ u ∈ hd (rn n), E.run q = pt (L₁ u + y₀) ∧ D.run (ω q) = pt (L₂ u) := fun q hq' => by
    obtain ⟨u, hu, a1, a2⟩ := pq q hq'
    obtain ⟨_, ⟨v, hv, rfl⟩, a3⟩ := hn ⟨q, hq', rfl⟩
    have : v = u := i₁ v (rn_sub n hv) u (Bd_ball hu) (OnePoint.coe_injective (a3.trans a1))
    subst this
    exact ⟨v, ⟨hu.1, (mem_ball_zero_iff.1 hv).le⟩, a1, a2⟩
  have hdb : ∀ u ∈ hd (rn n), u ∈ ball (0:ℂ) 1 := fun u hu => mem_ball_zero_iff.2 (hu.2.trans_lt hr.2)
  -- the two samples
  obtain ⟨d, d1, -, d2, t', ht', d3⟩ := (hU.same _ hD _ hβ L₂ θ₂ L₁ θ₁ 0 S₂ S₁ (by rw [N25_2Pin.shift_zero]; exact hF)).2 rfl (rn n) hr (ω s₁) hω1 (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨q, hq', rfl⟩ := surjω a ha
    obtain ⟨u, hu, -, a2⟩ := pr q hq'
    exact ⟨u, hu, a2.symm⟩)
  change d.map (lft L₂) = D.part 0 (ω s₁) at d2
  change d.map (lft L₁) = β.part 0 t' at d3
  obtain ⟨-, m1, m2⟩ := N7_4Fin.map_facts' (lft_cont S₂ hr.2 d1)
  obtain ⟨-, m1', m2'⟩ := N7_4Fin.map_facts' (lft_cont S₁ hr.2 d1)
  rw [d2, N60_4Fin.part_tr D le_rfl hω1.1 hω1.2] at m2
  rw [d3, N60_4Fin.part_tr β le_rfl ht'.1 ht'.2] at m2'
  have m3 : D.run (ω s₁) = lft L₂ (d.run 1) := by rw [← m1, d2]; exact (N60_4Fin.part_finish D 0 (ω s₁)).symm
  have m3' : β.run t' = lft L₁ (d.run 1) := by rw [← m1', d3]; exact (N60_4Fin.part_finish β 0 t').symm
  -- a point of the line and a point of `d`
  have same : ∀ q ∈ Icc 0 s₁, ∀ p ∈ d.trace, D.run (ω q) = lft L₂ p → E.run q = translate y₀ (lft L₁ p) := fun q hq' p hp e => by
    obtain ⟨u, hu, a1, a2⟩ := pr q hq'
    obtain ⟨v, hv, rfl⟩ := d1 hp
    have h1 : L₂ u = L₂ v := OnePoint.coe_injective (a2.symm.trans e)
    rw [a1, S₂.inj (hdb u hu) (hdb v hv) h1]; rfl
  refine ⟨t', ht', hs, ht'.1, ?_, ?_, ?_⟩
  · show E.run 0 = translate y₀ (β.run 0)
    rw [hE, show β.run 0 = pt 0 from (hU.good _ hβ).1.start]
    show _ = pt (0 + y₀); rw [zero_add]; rfl
  · show E.run s₁ = translate y₀ (β.run t')
    rw [m3']; exact same s₁ i1 _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ m3
  · show _ = (fun s => translate y₀ (β.run s)) '' Icc 0 t'
    rw [← image_image (translate y₀) β.run, m2', image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq', rfl⟩
      have h1 : D.run (ω q) ∈ lft L₂ '' d.trace := m2 ▸ ⟨ω q, ⟨by rw [← hω0]; exact hωm.monotoneOn i0 hq' hq'.1, hωm.monotoneOn hq' i1 hq'.2⟩, rfl⟩
      obtain ⟨p, hp, e⟩ := h1
      exact ⟨p, hp, (same q hq' p hp e.symm).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      have h1 : lft L₂ p ∈ D.run '' Icc 0 (ω s₁) := m2 ▸ ⟨p, hp, rfl⟩
      obtain ⟨a, ha, e⟩ := h1
      obtain ⟨q, hq', rfl⟩ := surjω a ha
      exact ⟨q, hq', same q hq' p hp e⟩

end IGBlueprint.Lib.N72_4Fin.Mg.Fla
