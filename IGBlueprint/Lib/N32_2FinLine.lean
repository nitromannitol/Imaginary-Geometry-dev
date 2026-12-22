import IGBlueprint.Lib.N32_2FinDefs

/-!
# Node 32.2, step 2: a dense order with small gaps gives a continuous curve

A countable dense order without ends is the order of `ℚ` (Cantor). The points, read as a function on `ℚ`, have small
oscillation near every real time: finitely many points separate all pairs which are not close, and near the time `x` the only
separating time is `x` itself. So the function extends to a continuous curve on `ℝ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N32_2Fin

/-- A function on `ℚ` with bounded order intervals, whose distant pairs are separated by finitely many times, is Cauchy at
each real time. -/
theorem line_cauchy {p : ℚ → ℂ} (hb : ∀ a b : ℚ, a < b → Bornology.IsBounded (p '' Ioo a b))
    (hg : ∀ R ε : ℝ, 0 < ε → ∃ F : Set ℚ, F.Finite ∧ ∀ x y, ‖p x‖ ≤ R → ‖p y‖ ≤ R → ε ≤ dist (p x) (p y) → x < y →
      ∃ z ∈ F, x < z ∧ z < y) (x : ℝ) : Cauchy (map p (comap ((↑) : ℚ → ℝ) (𝓝 x))) := by
  have hne : (comap ((↑) : ℚ → ℝ) (𝓝 x)).NeBot := Rat.isDenseEmbedding_coe_real.isDenseInducing.comap_nhds_neBot x
  refine Metric.cauchy_iff.2 ⟨hne.map p, fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := exists_rat_lt x
  obtain ⟨b, hb'⟩ := exists_rat_gt x
  obtain ⟨R, hR⟩ := (hb a b (by exact_mod_cast ha.trans hb')).exists_norm_le
  obtain ⟨F, hF, hsep⟩ := hg R (ε / 2) (by positivity)
  have hK : (((↑) : ℚ → ℝ) '' F \ {x})ᶜ ∈ 𝓝 x :=
    ((hF.image _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hK
  have hV : Metric.ball x δ ∩ Ioo (a : ℝ) b ∈ 𝓝 x := inter_mem (Metric.ball_mem_nhds x hδ) (Ioo_mem_nhds ha hb')
  set V := Metric.ball x δ ∩ Ioo (a : ℝ) b with hVd
  have hVc : V.OrdConnected := by
    rw [hVd, Real.ball_eq_Ioo]; exact ordConnected_Ioo.inter ordConnected_Ioo
  have hn : ∀ q : ℚ, (q : ℝ) ∈ V → ‖p q‖ ≤ R := fun q hq =>
    hR _ ⟨q, ⟨by exact_mod_cast hq.2.1, by exact_mod_cast hq.2.2⟩, rfl⟩
  have hz : ∀ z ∈ F, (z : ℝ) ∈ V → (z : ℝ) = x := fun z hz hzV => by
    by_contra h; exact hball hzV.1 ⟨⟨z, hz, rfl⟩, h⟩
  have key : ∀ q q' : ℚ, (q : ℝ) ∈ V → (q' : ℝ) ∈ V → q < q' → dist (p q) (p q') < ε := by
    intro q q' hq hq' hlt
    by_contra hcon
    obtain ⟨z, hzF, h1, h2⟩ := hsep q q' (hn q hq) (hn q' hq') (by linarith [not_lt.1 hcon]) hlt
    have hzV : (z : ℝ) ∈ V := hVc.out hq hq' ⟨by exact_mod_cast h1.le, by exact_mod_cast h2.le⟩
    have hzx := hz z hzF hzV
    have e1 : dist (p q) (p z) < ε / 2 := by
      by_contra h
      obtain ⟨w, hwF, h3, h4⟩ := hsep q z (hn q hq) (hn z hzV) (not_lt.1 h) h1
      have hwx := hz w hwF (hVc.out hq hzV ⟨by exact_mod_cast h3.le, by exact_mod_cast h4.le⟩)
      exact h4.ne (by exact_mod_cast hwx.trans hzx.symm)
    have e2 : dist (p z) (p q') < ε / 2 := by
      by_contra h
      obtain ⟨w, hwF, h3, h4⟩ := hsep z q' (hn z hzV) (hn q' hq') (not_lt.1 h) h2
      have hwx := hz w hwF (hVc.out hzV hq' ⟨by exact_mod_cast h3.le, by exact_mod_cast h4.le⟩)
      exact h3.ne (by exact_mod_cast hzx.trans hwx.symm)
    exact hcon ((dist_triangle _ (p z) _).trans_lt (by linarith))
  refine ⟨p '' (((↑) : ℚ → ℝ) ⁻¹' V), image_mem_map (preimage_mem_comap hV), ?_⟩
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  rcases lt_trichotomy q q' with h | rfl | h
  · exact key q q' hq hq' h
  · rwa [dist_self]
  · rw [dist_comm]; exact key q' q hq' hq h

/-- **Step 2: the extension to the line.** -/
theorem lineStep : LineStep := by
  classical
  intro S r hc hne htri hirr htr hd hno hb hg
  let r' : S → S → Prop := fun a b => r a b
  have : IsStrictTotalOrder S r' :=
    { trichotomous := fun a b h1 h2 => by
        by_contra h
        exact h1 ((htri a a.2 b b.2 fun e => h (Subtype.ext e)).2 h2)
      irrefl := fun a => hirr a a.2
      trans := fun a b c => htr a a.2 b b.2 c c.2 }
  let : LinearOrder S := linearOrderOfSTO r'
  have hlt : ∀ a b : S, a < b ↔ r a b := fun a b => Iff.rfl
  have : Countable S := hc.to_subtype
  have : Nonempty S := hne.to_subtype
  have : DenselyOrdered S := ⟨fun a b h => by
    obtain ⟨w, hw, h1, h2⟩ := hd a a.2 b b.2 h
    exact ⟨⟨w, hw⟩, h1, h2⟩⟩
  have : NoMinOrder S := ⟨fun a => by
    obtain ⟨u, hu, w, hw, h1, h2⟩ := hno a a.2
    exact ⟨⟨u, hu⟩, h1⟩⟩
  have : NoMaxOrder S := ⟨fun a => by
    obtain ⟨u, hu, w, hw, h1, h2⟩ := hno a a.2
    exact ⟨⟨w, hw⟩, h2⟩⟩
  obtain ⟨φ⟩ := Order.iso_of_countable_dense S ℚ
  let p : ℚ → ℂ := fun q => (φ.symm q : ℂ)
  have hpr : ∀ q q' : ℚ, q < q' ↔ r (p q) (p q') := fun q q' => by rw [← φ.symm.lt_iff_lt, hlt]
  have hC := line_cauchy (p := p) (fun a b hab => by
      refine (hb (p a) (φ.symm a).2 (p b) (φ.symm b).2 ((hpr a b).1 hab)).subset ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨(φ.symm q).2, (hpr a q).1 hq.1, (hpr q b).1 hq.2⟩)
    (fun R ε hε => by
      obtain ⟨Z, hZS, hZ, h⟩ := hg R ε hε
      refine ⟨p ⁻¹' Z, hZ.preimage (fun a _ b _ hab => φ.symm.injective (Subtype.ext hab)), fun x y hx hy hxy hlt' => ?_⟩
      obtain ⟨z, hz, h1, h2⟩ := h (p x) (φ.symm x).2 (p y) (φ.symm y).2 hx hy hxy ((hpr x y).1 hlt')
      have hz' : p (φ ⟨z, hZS hz⟩) = z := by simp [p]
      exact ⟨φ ⟨z, hZS hz⟩, by rw [mem_preimage, hz']; exact hz, by rw [hpr, hz']; exact h1, by rw [hpr, hz']; exact h2⟩)
  have hL : ∀ x : ℝ, ∃ c, Tendsto p (comap ((↑) : ℚ → ℝ) (𝓝 x)) (𝓝 c) := fun x => CompleteSpace.complete (hC x)
  have di := Rat.isDenseEmbedding_coe_real.isDenseInducing
  let T : ℂ → ℝ := fun u => if h : u ∈ S then (φ ⟨u, h⟩ : ℝ) else 0
  have hT : ∀ u (h : u ∈ S), T u = φ ⟨u, h⟩ := fun u h => dite_eq_left h
  refine ⟨T, di.extend p, di.continuous_extend hL, ?_, fun u hu v hv => ?_, fun u hu => ?_⟩
  · refine Rat.isDenseEmbedding_coe_real.dense.mono ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨p q, (φ.symm q).2, by rw [hT _ (φ.symm q).2]; simp⟩
  · rw [hT u hu, hT v hv, Rat.cast_lt, φ.lt_iff_lt, hlt]
  · rw [hT u hu, di.extend_eq' hL]; simp [p]

end IGBlueprint.Lib.N32_2Fin
