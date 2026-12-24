import IGBlueprint.Lib.N78_MvcRun

/-!
# Node 78.1, `ContSidesStep`: from a chart in the half plane to a chart in the slit

`Fr`: the seed line `L` with its slit, the chosen corner `σ`, the chord `c`, the mean `g` in the half plane and the mean `g'` in the slit.
`Bk`: the chart `φ'` in the slit behind the chart `φ`. `enter`: a run of the image of `c` gives such a chart; `Bk.run`: the run in the slit;
`Bk.val`: values; `Bk.wall`: walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

/-- The slit with the chord and the two means. -/
structure Fr (q : ℝ) (L : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ) (σ : Side) (c : Curve) (g g' : ℂ → ℝ) : Prop where
  S : Slit L z x e p
  pos : 0 < σ.sign * x
  inn : Inn c
  far : realPt (e σ.opp - e σ) ∈ c.trace → c.finish = realPt (e σ.opp - e σ)
  val : ∀ u ∈ H \ c.finiteTrace, g (Uy L (e σ) u) - chi q * L.hydroArg (u + (e σ : ℂ)) = g' u
  wide : WideSides q c.finiteTrace g' c
  near : ∀ t ∈ uIoo (p - e σ) 0, Tendsto g' (𝓝[H] ((t : ℝ) : ℂ)) (𝓝 (-σ.sign * lam q))

/-- The removed set in the half plane. -/
def TT (L : Curve) (y : ℝ) (c : Curve) : Set ℂ := L.finiteTrace ∪ (c.map (Fy L y)).finiteTrace

/-- The chart in the slit behind the chart `φ`. -/
structure Bk (L : Curve) (y : ℝ) (c : Curve) (φ : ℂ → ℂ) (a : ℂ → ℝ) (s t : ℝ) (φ' : ℂ → ℂ) (a' : ℂ → ℝ) : Prop where
  chart : IsChart c.finiteTrace φ' a'
  cont : ContinuousOn φ' (H ∪ bar s t)
  inn : ∀ u ∈ H, φ' u ∈ H \ c.finiteTrace ∧ Uy L y (φ' u) = φ u
  arg : ∀ u ∈ H, a' u = a u - L.hydroArg (φ' u + (y : ℂ))
  bdry : ∀ v ∈ Ioo s t, 0 ≤ (φ' (v : ℂ)).im ∧ Fy L y (pt (φ' (v : ℂ))) = pt (φ (v : ℂ))

variable {q : ℝ} {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} {σ : Side} {c : Curve} {g g' : ℂ → ℝ} {φ φ' : ℂ → ℂ} {a a' : ℂ → ℝ} {s t u v : ℝ} {ρ : ℝ → ℝ}

theorem cont_mono (h : ContinuousOn φ (H ∪ bar s t)) (hu : s ≤ u) (hv : v ≤ t) : ContinuousOn φ (H ∪ bar u v) :=
  h.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo hu hv)))

theorem at_bar (h : ContinuousOn φ (H ∪ bar s t)) {r : ℝ} (hr : r ∈ Ioo s t) : Tendsto φ (𝓝[H] (r : ℂ)) (𝓝 (φ (r : ℂ))) :=
  (h (r : ℂ) (.inr ⟨r, hr, rfl⟩)).tendsto.mono_left (nhdsWithin_mono _ subset_union_left)

theorem inj_of (h : StrictMonoOn ρ (Ioo u v) ∨ StrictAntiOn ρ (Ioo u v)) : InjOn ρ (Ioo u v) := h.elim (fun h => h.injOn) fun h => h.injOn

/-- **A run of the continuation lies at a component outside the seed line.** -/
theorem enter (F : Fr q L z x p e σ c g g') (hch : IsChart (TT L (e σ) c) φ a) (hφ : ContinuousOn φ (H ∪ bar s t)) (hu : s ≤ u) (huv : u < v) (hv : v ≤ t)
    (h : OnLine φ (c.map (Fy L (e σ))) ρ u v) (hm : StrictMonoOn ρ (Ioo u v) ∨ StrictAntiOn ρ (Ioo u v)) :
    ∃ φ' a', Bk L (e σ) c φ a s t φ' a' := by
  have S := F.S
  have hU := Uy_conf S (e σ)
  suffices hx : ∃ w ∈ H, φ w ∈ Uy L (e σ) '' H by
    obtain ⟨φ', a', h1, h2, h3, h4, h5⟩ := back_chart S (e σ) F.inn.sub hch hφ hx
    exact ⟨φ', a', h1, h2, h3, h4, h5⟩
  by_contra! hcon
  obtain ⟨d1, d2, d3, d4⟩ := Dy_facts S (e σ)
  obtain ⟨τ, t1, t2, t3, t4⟩ := times S (e σ) F.inn.sub F.inn.1 h
  obtain ⟨r, hr, w, hw, hwe⟩ := half_time F.inn huv t1 (inj_of (hm.imp t3 t4)) fun x hx => (t2 x hx).1
  have h1 : φ (r : ℂ) = Uy L (e σ) w := by
    have h2 := (t2 r hr).2
    rw [← hwe, Fy_pt S (e σ) hw] at h2
    exact OnePoint.coe_injective h2
  have ho : IsOpen (Uy L (e σ) '' H) := hU.isOpen QuantumZipper.isOpen_H subset_rfl
  have hl := at_bar hφ (r := r) ⟨hu.trans_lt hr.1, hr.2.trans_le hv⟩
  have := bot_real' r
  obtain ⟨w', h2, h3⟩ := ((hl.eventually (ho.mem_nhds (h1 ▸ ⟨w, hw, rfl⟩))).and self_mem_nhdsWithin).exists
  exact hcon w' h3 h2

/-- **The run in the slit.** -/
theorem Bk.run (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (hu : s ≤ u) (hv : v ≤ t) (h : OnLine φ (c.map (Fy L (e σ))) ρ u v)
    (hm : StrictMonoOn ρ (Ioo u v) ∨ StrictAntiOn ρ (Ioo u v)) : ∃ τ, GRun φ' c.run (Icc 0 1) τ u v ∧ (StrictMonoOn ρ (Ioo u v) → StrictMonoOn τ (Ioo u v)) ∧
      (StrictAntiOn ρ (Ioo u v) → StrictAntiOn τ (Ioo u v)) := by
  have S := F.S
  obtain ⟨τ, t1, t2, t3, t4⟩ := times S (e σ) F.inn.sub F.inn.1 h
  have hsub : Ioo u v ⊆ Ioo s t := Ioo_subset_Ioo hu hv
  refine ⟨τ, ⟨t1, fun x hx => ⟨(t2 x hx).1, ?_⟩⟩, t3, t4⟩
  by_contra hne
  have hin : ∀ w ∈ Ioo u v, c.run (τ w) ∈ half → pt (φ' (w : ℂ)) = c.run (τ w) := fun w hw h1 => by
    obtain ⟨b1, b2⟩ := B.bdry w (hsub hw)
    have h2 := b2.trans (t2 w hw).2
    have h3 : pt (φ' (w : ℂ)) ∈ closure half := N4_5.pt_mem_closure_half b1
    have h4 : pt (φ' (w : ℂ)) ∈ half := by
      by_contra h5; exact Fy_off S (e σ) _ h3 h5 (h2 ▸ mem_image_of_mem _ h1)
    exact Fy_inj S (e σ) h4 h1 h2
  -- the points of difference are an open set
  have hc1 : ContinuousAt (fun w : ℝ => pt (φ' (w : ℂ))) x := by
    have h1 : ContinuousOn (fun w : ℝ => φ' (w : ℂ)) (Ioo s t) :=
      B.cont.comp Complex.continuous_ofReal.continuousOn fun w hw => .inr ⟨w, hw, rfl⟩
    exact (OnePoint.continuous_coe.tendsto _).comp (h1.continuousAt (Ioo_mem_nhds (hsub hx).1 (hsub hx).2))
  have hc2 : ContinuousAt (fun w => c.run (τ w)) x := ((N62_6Fin.run_c c).tendsto _).comp (t1.continuousAt (Ioo_mem_nhds hx.1 hx.2))
  obtain ⟨u', v', h1, h2⟩ := (mem_nhds_iff_exists_Ioo_subset).1 (((hc1.prodMk hc2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (by exact hne))).and
    (Ioo_mem_nhds hx.1 hx.2))
  have h3 : Ioo u' v' ⊆ Ioo u v := fun w hw => (h2 hw).2
  obtain ⟨w, hw, hwh⟩ := half_time F.inn (h1.1.trans h1.2) (t1.mono h3) ((inj_of (hm.imp t3 t4)).mono h3) fun w hw => (t2 w (h3 hw)).1
  exact (h2 hw).1 (hin w (h3 hw) hwh)

theorem Bk.val (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') {w : ℝ} (h : HasVal q g' φ' a' u v w) : HasVal q g φ a u v w := fun x hx => by
  refine (h x hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨b1, b2⟩ := B.inn y hy
  rw [← F.val _ b1, b2, B.arg y hy]
  ring

/-- The boundary value of `φ'` where `φ` is real or on the seed line. -/
theorem Bk.real (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') {r : ℝ} (hr : r ∈ Ioo s t)
    (h : (φ (r : ℂ)).im = 0 ∨ φ (r : ℂ) ∈ L.finiteTrace) : φ' (r : ℂ) = (((φ' (r : ℂ)).re : ℝ) : ℂ) := by
  obtain ⟨b1, b2⟩ := B.bdry r hr
  refine Complex.ext (by simp) ?_
  rw [Complex.ofReal_im]
  by_contra hne
  have h1 : φ' (r : ℂ) ∈ H := lt_of_le_of_ne b1 (Ne.symm hne)
  rw [Fy_pt F.S _ h1] at b2
  have h2 : φ (r : ℂ) ∈ H \ L.finiteTrace := by
    rw [← OnePoint.coe_injective b2]
    exact F.S.ext_sub_H (Uy_image F.S (e σ) ▸ mem_image_of_mem _ h1)
  rcases h with h | h
  · exact h2.1.ne' h
  · exact h2.2 h

/-- Where `φ'` is real along an interval it is strictly increasing there, and its argument is constant. -/
theorem Bk.mono (B : Bk L (e σ) c φ a s t φ' a') (hu : s ≤ u) (huv : u < v) (hv : v ≤ t) (h : ∀ r ∈ Ioo u v, φ' (r : ℂ) = (((φ' (r : ℂ)).re : ℝ) : ℂ)) :
    StrictMonoOn (fun r : ℝ => (φ' (r : ℂ)).re) (Ioo u v) ∧ (∃ n : ℤ, ∀ r ∈ Ioo u v, Tendsto a' (𝓝[H] (r : ℂ)) (𝓝 (2 * π * (n : ℝ)))) ∧
      ∀ r ∈ Ioo u v, Tendsto φ' (𝓝[H] (r : ℂ)) (𝓝[H] (((φ' (r : ℂ)).re : ℝ) : ℂ)) := by
  obtain ⟨z₀, -, h1, h2, h3, h4⟩ := B.chart
  have hb : ∀ r ∈ Ioo u v, r ∈ Ioo s t := fun r hr => ⟨hu.trans_lt hr.1, hr.2.trans_le hv⟩
  have hm : MapsTo φ' H H := fun w hw => (B.inn w hw).1.1
  have him : ∀ r ∈ Ioo u v, Tendsto (fun w => (φ' w).im) (𝓝[H] (r : ℂ)) (𝓝 0) := fun r hr => by
    have h5 := (Complex.continuous_im.tendsto _).comp (at_bar B.cont (hb r hr))
    rwa [h r hr, Complex.ofReal_im] at h5
  obtain ⟨m, m1, m2, m3⟩ := real_map h1 hm h2 him
  have hme : ∀ r ∈ Ioo u v, φ' (r : ℂ) = ((m r : ℝ) : ℂ) := fun r hr => by
    have := bot_real' r
    exact tendsto_nhds_unique (at_bar B.cont (hb r hr)) ((m3 r hr).1.mono_right nhdsWithin_le_nhds)
  have hre : ∀ r ∈ Ioo u v, (φ' (r : ℂ)).re = m r := fun r hr => by rw [hme r hr, Complex.ofReal_re]
  refine ⟨fun r hr r' hr' hlt => ?_, arg_const h4 huv fun r hr => ?_, fun r hr => ?_⟩
  · show (φ' (r : ℂ)).re < (φ' (r' : ℂ)).re
    rw [hre r hr, hre r' hr']; exact m1 hr hr' hlt
  · obtain ⟨-, G, ε, h5, -⟩ := m3 r hr; exact ⟨G, ε, h5⟩
  · rw [hre r hr]; exact (m3 r hr).1

/-- **A wall in the half plane is a wall in the slit**, up to finitely many points. -/
theorem Bk.wall (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (hu : s ≤ u) (huv : u < v) (hv : v ≤ t) {m : ℤ} (h : OnWall φ a u v m) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ r ∈ Ioo u v, r ∉ E → (φ' (r : ℂ)).im = 0 ∧ Tendsto a' (𝓝[H] (r : ℂ)) (𝓝 (2 * π * (m : ℝ))) := by
  have hb : ∀ r ∈ Ioo u v, r ∈ Ioo s t := fun r hr => ⟨hu.trans_lt hr.1, hr.2.trans_le hv⟩
  have hre : ∀ r ∈ Ioo u v, φ' (r : ℂ) = (((φ' (r : ℂ)).re : ℝ) : ℂ) := fun r hr => B.real F (hb r hr) (.inl (h r hr).1)
  obtain ⟨m1, -, m3⟩ := B.mono hu huv hv hre
  refine ⟨Ioo u v ∩ (fun r : ℝ => (φ' (r : ℂ)).re) ⁻¹' {e .left - e σ, e .right - e σ}, ?_, fun r hr hrE => ⟨by rw [hre r hr, Complex.ofReal_im], ?_⟩⟩
  · refine Set.Finite.of_finite_image ((Set.toFinite {e .left - e σ, e .right - e σ}).subset ?_) (m1.injOn.mono inter_subset_left)
    rintro _ ⟨r, hr, rfl⟩; exact hr.2
  · set w := (φ' (r : ℂ)).re with hw
    have h1 : w + e σ ∉ Icc (e .left) (e .right) := fun h1 => by
      have h2 := (B.bdry r (hb r hr)).2
      rw [hre r hr] at h2
      have h3 : L.hydroChart (realPt (w + e σ)) = pt (φ (r : ℂ)) := by rw [F.S.f_real, ← h2]; exact (Fy_real F.S _ _).symm
      have h4 := F.S.inner_mem h1
      rw [h3] at h4
      rw [F.S.trace_real h4 (h r hr).1] at h3
      refine hrE ⟨hr, ?_⟩
      show w ∈ ({_, _} : Set ℝ)
      rcases (F.S.corner _).1 h3 with h5 | h5
      · exact .inl (by linarith)
      · exact .inr (by show w = _; linarith)
    have h2 : Tendsto (fun y => L.hydroArg (φ' y + (e σ : ℂ))) (𝓝[H] (r : ℂ)) (𝓝 0) := by
      refine (N63_6Fin.slit_out F.S h1).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h3 := ((m3 r hr).mono_right nhdsWithin_le_nhds).add_const (e σ : ℂ)
        rwa [← Complex.ofReal_add] at h3
      · filter_upwards [self_mem_nhdsWithin] with y hy using add_mem _ (B.inn y hy).1.1
    have h3 := (h r hr).2.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (B.arg y hy).symm

theorem Bk.wall_left (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (hu : s ≤ u) (huv : u < v) (hv : v ≤ t) {m : ℤ} (h : OnWall φ a u v m) :
    ∃ u' ∈ Ioo u v, OnWall φ' a' u' v m := by
  obtain ⟨E, hE, h1⟩ := B.wall F hu huv hv h
  have h2 : ∀ᶠ r in 𝓝[<] v, r ∉ E := by
    have h3 : ∀ᶠ r in 𝓝 v, r ∉ E \ {v} := (hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with r h4 h5 h6 using h4 ⟨h6, (ne_of_lt h5)⟩
  obtain ⟨u', h3, h4⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' huv).1 h2
  refine ⟨max u' ((u + v) / 2), ⟨lt_max_of_lt_right (by linarith), max_lt h3 (by linarith)⟩, fun r hr => ?_⟩
  exact h1 r ⟨by linarith [(le_max_right u' ((u + v) / 2)).trans_lt hr.1], hr.2⟩ (h4 ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩)

theorem Bk.wall_right (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (hu : s ≤ u) (huv : u < v) (hv : v ≤ t) {m : ℤ} (h : OnWall φ a u v m) :
    ∃ v' ∈ Ioo u v, OnWall φ' a' u v' m := by
  obtain ⟨E, hE, h1⟩ := B.wall F hu huv hv h
  have h2 : ∀ᶠ r in 𝓝[>] u, r ∉ E := by
    have h3 : ∀ᶠ r in 𝓝 u, r ∉ E \ {u} := (hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with r h4 h5 h6 using h4 ⟨h6, (ne_of_gt h5)⟩
  obtain ⟨v', h3, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' huv).1 h2
  refine ⟨min v' ((u + v) / 2), ⟨lt_min h3 (by linarith), min_lt_of_right_lt (by linarith)⟩, fun r hr => ?_⟩
  exact h1 r ⟨hr.1, by linarith [hr.2.trans_le (min_le_right v' ((u + v) / 2))]⟩ (h4 ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩)

end IGBlueprint.Lib.N78_Mvc
