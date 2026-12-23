import IGBlueprint.Lib.N53_2FinGap

/-!
# Node 53.2: the end of one side of a joint

One line `M` with its side `O` toward the gap, its foot `m` and a contact with the next line at the parameter `σ₁` (in the parameter of `lineArc`).
`near_side`: the boundary function on `[μ, σ₁)`. `far_side`, `far_foot`: its limit at the contact is the limit `β` of the access through the gap;
if the contact is the foot, the last value of the flank is `β`. `touch`: contacts shortly before the foot.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N29_5Fin (Diam pk pk_mem continuous_pk pk_injective lineArc lt Below Gap)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {U : Window} {s : ℝ} {f : SphereMap} {E : Set ℂ} {M : ℝ → ℂ} {O O' : Set ℂ} {Ψ : ℂ → ℂ} {e m X μ σ₁ : ℝ}

theorem lt_tend (hμ : μ ∈ Ioo (0 : ℝ) 1) : Tendsto lt (𝓝[<] μ) (𝓝[<] (lt μ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(N29_5Fin.continuousOn_lt.continuousAt (Ioo_mem_nhds hμ.1 hμ.2)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hμ.1] with t ht using N29_5Fin.lt_strictMono ⟨ht.1, ht.2.trans hμ.2⟩ hμ ht.2

theorem Flk.acc (k : Flk U f s M O' Ψ e m X) : Acc U (map Ψ (𝓝[H] (e : ℂ))) (pk (M m)) where
  ne := by have := half_neBot e; infer_instance
  tend := tendsto_map'_iff.2 ((continuous_pk.tendsto _).comp k.tend)
  conn := fun A hA => by
    obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (show Ψ ⁻¹' A ∈ 𝓝[H] (e : ℂ) from hA)
    refine ⟨_, image_mem_map (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ hρ))), ?_, k.conn ρ⟩
    rintro _ ⟨z, hz, rfl⟩; exact h1 ⟨hz.2, hz.1⟩
  dom := Filter.mem_of_superset (image_mem_map self_mem_nhdsWithin) (by rintro _ ⟨z, hz, rfl⟩; exact (k.dom z hz).2)

theorem Flk.imp_eq (h : Chart U s f) (d : Dom U E) (k : Flk U f s M O' Ψ e m X) (hE : M m ∈ E) : imp f s X = pt (pk (M m)) := by
  obtain ⟨x, h1, -, h2⟩ := k.acc.lim h (pk_Pk _) (out_pt fun hz => d.off _ hz hE)
  have := half_neBot e
  have h3 : X = x := Complex.ofReal_injective (tendsto_nhds_unique (tendsto_map'_iff.2 k.lim) h1)
  rw [h3, h2]

/-- **The boundary function on one side of a joint**, in the parameter of `lineArc`. -/
theorem near_side (h : Chart U s f) (d : Dom U E) (S : Sd M O O') (k : Flk U f s M O' Ψ e m X) (hμ : μ ∈ Ioo (0 : ℝ) 1) (hm : lt μ = m)
    (hσ : μ < σ₁) (h1 : σ₁ ≤ 1) (hE : ∀ t, m ≤ t → M t ∈ E) (hN : ∀ σ ∈ Ico μ σ₁, Eᶜ ∈ 𝓝[O] (M (lt σ))) (ho : ∀ᶠ t in 𝓝[<] m, M t ∉ E) :
    ∃ b : ℝ → ℝ, (∀ σ ∈ Ico μ σ₁, Om U ∈ 𝓝[O] (M (lt σ)) ∧ Tendsto (psi f s) (𝓝[O] (M (lt σ))) (𝓝 (b σ : ℂ)) ∧ imp f s (b σ) = pt (lineArc M σ)) ∧
      ContinuousOn b (Ico μ σ₁) ∧ InjOn b (Ico μ σ₁) ∧ b μ = X := by
  have hsub : Ico μ σ₁ ⊆ Ioo 0 1 := fun σ hσ => ⟨hμ.1.trans_le hσ.1, hσ.2.trans_le h1⟩
  have hge : ∀ σ ∈ Ico μ σ₁, m ≤ lt σ := fun σ hσ => by rw [← hm]; exact N29_5Fin.lt_strictMono.monotoneOn hμ (hsub hσ) hσ.1
  have hc := N29_5Fin.continuousOn_lt.mono hsub
  have hi := N29_5Fin.lt_strictMono.injOn.mono hsub
  have hJ : (lt '' Ico μ σ₁).OrdConnected := (isPreconnected_Ico.image _ hc).ordConnected
  obtain ⟨b, b1, b2, b3, b4⟩ := k.start h d S hJ ⟨μ, ⟨le_rfl, hσ⟩, hm⟩ (by rintro _ ⟨σ, hσ, rfl⟩; exact hE _ (hge σ hσ))
    (by rintro _ ⟨σ, hσ, rfl⟩; exact hN σ hσ) ho
  refine ⟨b ∘ lt, fun σ hσ => ?_, b2.comp hc (mapsTo_image _ _), b3.comp hi (mapsTo_image _ _), by rw [Function.comp, hm, b4]⟩
  obtain ⟨a1, a2, a3⟩ := b1 _ ⟨σ, hσ, rfl⟩
  exact ⟨a1, a2, by rw [Function.comp, a3, N29_5Fin.lineArc_mid (hsub hσ)]⟩

theorem out_q (d : Dom U E) (hσ : σ₁ ∈ Ioc (0 : ℝ) 1) (hE : σ₁ < 1 → M (lt σ₁) ∈ E) :
    lineArc M σ₁ ∈ Pk ∧ expPacked (pt (lineArc M σ₁)) ∉ onSphere U := by
  rcases hσ.2.lt_or_eq with h | rfl
  · rw [N29_5Fin.lineArc_mid ⟨hσ.1, h⟩]
    exact ⟨pk_Pk _, out_pt fun hz => d.off _ hz (hE h)⟩
  · rw [N29_5Fin.lineArc_one]
    refine ⟨.inr (.inl rfl), ?_⟩
    rw [N42_4Fin.expPacked_one]
    rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e

theorem freq_cl {S A : Set ℂ} {z : ℂ} (hS : S ⊆ A) (hz : z ∈ closure S) : ∃ᶠ Z in 𝓝[A] z, Z ∈ S := by
  rw [frequently_nhdsWithin_iff]
  exact (mem_closure_iff_frequently.1 hz).mono fun y hy => ⟨hy, hS hy⟩

/-- The gap before the contact, seen from one of the two lines. -/
structure Cel (E : Set ℂ) (M : ℝ → ℂ) (O : Set ℂ) (σ₁ : ℝ) (F : Filter ℂ) (C : Set ℂ) : Prop where
  ne : F.NeBot
  tend : Tendsto pk F (𝓝 (lineArc M σ₁))
  mem : C ∈ F
  side : C ⊆ O
  off : ∀ z ∈ C, z ∉ E
  conn : IsPreconnected C
  small : ∀ A ∈ F, ∃ S ∈ F, S ⊆ A ∧ IsPreconnected S ∧ ∀ᶠ σ in 𝓝[<] σ₁, M (lt σ) ∈ closure S

variable {F : Filter ℂ} {C : Set ℂ}

theorem Cel.acc (c : Cel E M O σ₁ F C) (hC : C ⊆ Om U) : Acc U F (lineArc M σ₁) :=
  ⟨c.ne, c.tend, fun A hA => by obtain ⟨S, h1, h2, h3, -⟩ := c.small A hA; exact ⟨S, h1, h2, h3⟩, Filter.mem_of_superset c.mem hC⟩

/-- **The far end of the boundary function.** -/
theorem far_side (h : Chart U s f) (d : Dom U E) (hμ : 0 < μ) (hσ : μ < σ₁) (h1 : σ₁ ≤ 1) (hE : σ₁ < 1 → M (lt σ₁) ∈ E)
    (c : Cel E M O σ₁ F C) {b : ℝ → ℝ}
    (hb : ∀ σ ∈ Ico μ σ₁, Om U ∈ 𝓝[O] (M (lt σ)) ∧ Tendsto (psi f s) (𝓝[O] (M (lt σ))) (𝓝 (b σ : ℂ))) :
    ∃ β : ℝ, Tendsto (psi f s) F (𝓝 (β : ℂ)) ∧ imp f s β = pt (lineArc M σ₁) ∧ Tendsto b (𝓝[<] σ₁) (𝓝 β) := by
  have hC : C ⊆ Om U := by
    obtain ⟨S, h2, h3, h4, h5⟩ := c.small C c.mem
    obtain ⟨σ, h6, h7⟩ := (h5.and (Ico_mem_nhdsLT hσ)).exists
    obtain ⟨z, h8, h9⟩ := ((freq_cl (h3.trans c.side) h6).and_eventually (hb σ h7).1).exists
    exact d.full c.conn c.off ⟨z, h3 h8, h9⟩
  obtain ⟨h2, h3⟩ := out_q d ⟨hμ.trans hσ, h1⟩ hE
  obtain ⟨β, h4, -, h5⟩ := (c.acc hC).lim h h2 h3
  refine ⟨β, h4, h5, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h6⟩ := close h h2 h3 hε
  obtain ⟨S, h7, h8, h9, h10⟩ := c.small _ (Filter.inter_mem (c.tend (ball_mem_nhds _ hδ)) c.mem)
  have := c.ne
  filter_upwards [h10, Ico_mem_nhdsLT hσ] with σ h11 h12
  have h13 := h6 S _ F _ _ h9 (fun z hz => hC (h8 hz).2) (fun z hz => (h8 hz).1) (hb σ h12).2 h4
    (freq_cl (fun z hz => c.side (h8 hz).2) h11) (Eventually.frequently h7)
  rwa [← dist_eq_norm, Complex.dist_of_im_eq (by simp)] at h13

/-- **The flank reaches the contact.** -/
theorem far_foot (h : Chart U s f) (d : Dom U E) (S : Sd M O O') (k : Flk U f s M O' Ψ e m X) (hσ : σ₁ ∈ Ioo (0 : ℝ) 1) (hm : lt σ₁ = m)
    (hE : M m ∈ E) (c : Cel E M O σ₁ F C) (ho : ∀ᶠ t in 𝓝[<] m, M t ∉ E) :
    Tendsto (psi f s) F (𝓝 (X : ℂ)) := by
  have hlt := lt_tend hσ
  rw [hm] at hlt
  have hin := hlt.eventually (k.line_mem d ho)
  have hC : C ⊆ Om U := by
    obtain ⟨S, h2, h3, h4, h5⟩ := c.small C c.mem
    obtain ⟨σ, h6, h7⟩ := (h5.and hin).exists
    obtain ⟨z, h8, h9⟩ := mem_closure_iff_nhds.1 h6 _ (isOpen_Om.mem_nhds h7)
    exact d.full c.conn c.off ⟨z, h3 h9, h8⟩
  have hq : lineArc M σ₁ = pk (M m) := by rw [N29_5Fin.lineArc_mid hσ, hm]
  obtain ⟨h2, h3⟩ := out_q (M := M) d ⟨hσ.1, hσ.2.le⟩ fun _ => by rw [hm]; exact hE
  obtain ⟨β, h4, -, h5⟩ := (c.acc hC).lim h h2 h3
  have key : ((X : ℝ) : ℂ) = β := by
    refine lim_eq h h2 h3 (tendsto_map'_iff.2 k.lim) h4 fun δ hδ => ?_
    rw [hq]
    have hV := near_pk (z := M m) hδ
    obtain ⟨T, t1, t2, t3, t4⟩ := c.small _ (Filter.inter_mem (c.tend (ball_mem_nhds _ hδ)) c.mem)
    obtain ⟨ρ, hρ, c1⟩ := k.piece hV
    have hV' : ∀ᶠ t in 𝓝[<] m, M t ∈ pk ⁻¹' ball (pk (M m)) δ := nhdsWithin_le_nhds (S.line.cont.continuousAt.preimage_mem_nhds hV)
    obtain ⟨σ, a1, a2, a3, a4⟩ := (hin.and ((hlt.eventually (k.near ρ hρ)).and ((hlt.eventually hV').and t4))).exists
    refine ⟨_, link (k.conn ρ) t3 a2 a4, ?_, ?_, ?_, ?_⟩
    · refine insert_subset a1 (union_subset ?_ fun z hz => hC (t2 hz).2)
      rintro _ ⟨z, hz, rfl⟩; exact (k.dom z hz.1).2
    · rintro Z (rfl | hZ | hZ)
      · exact a3
      · exact c1 hZ
      · have := (t2 hZ).1; rwa [mem_preimage, hq] at this
    · exact k.freq hρ fun z hz => .inr (.inl hz)
    · have := c.ne
      exact (show ∀ᶠ z in F, z ∈ insert (M (lt σ)) (Ψ '' (H ∩ ball (e : ℂ) ρ) ∪ T) from
        Filter.mem_of_superset t1 fun z hz => .inr (.inr hz)).frequently
  rwa [key]

/-- **Contacts shortly before the foot**: the limit on the other line is close to the last value of the flank. -/
theorem touch (h : Chart U s f) (d : Dom U E) (k : Flk U f s M O' Ψ e m X) (hE : M m ∈ E) {O₂ : Set ℂ} (hO : O' ⊆ O₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] m, ∀ x : ℝ, Tendsto (psi f s) (𝓝[O₂] (M t)) (𝓝 (x : ℂ)) → |x - X| < ε := by
  obtain ⟨δ, hδ, h1⟩ := close h (pk_Pk (M m)) (out_pt fun hz => d.off _ hz hE) hε
  obtain ⟨ρ, hρ, c1⟩ := k.piece (near_pk (z := M m) hδ)
  filter_upwards [k.near ρ hρ] with t ht x hx
  have hs : Ψ '' (H ∩ ball (e : ℂ) ρ) ⊆ O' ∩ Om U := by rintro _ ⟨z, hz, rfl⟩; exact k.dom z hz.1
  have h2 := h1 _ _ _ x X (k.conn ρ) (fun z hz => (hs hz).2) (fun z hz => c1 hz) hx (tendsto_map'_iff.2 k.lim)
    (freq_cl (fun z hz => hO (hs hz).1) ht) (k.freq hρ Subset.rfl)
  rwa [← dist_eq_norm, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq] at h2

/-- **Both feet at the same point**: with a common point of the lines before the feet in the domain the last values are equal. -/
theorem touch_two (h : Chart U s f) (d : Dom U E) (k : Flk U f s M O' Ψ e m X) (hE : M m ∈ E) {N : ℝ → ℂ} {O₂ : Set ℂ} {Θ : ℂ → ℂ} {e' m' Y : ℝ}
    (k' : Flk U f s N O₂ Θ e' m' Y) (hN : N m' = M m) (hc : ∀ᶠ t in 𝓝[<] m, M t ∉ E) (hM : Continuous M)
    (hj : ∀ a < m, ∀ b < m', ∃ t ∈ Ioo a m, ∃ u ∈ Ioo b m', M t = N u) : X = Y := by
  refine Complex.ofReal_injective (lim_eq h (pk_Pk (M m)) (out_pt fun hz => d.off _ hz hE) (tendsto_map'_iff.2 k.lim) (tendsto_map'_iff.2 k'.lim) fun δ hδ => ?_)
  have hV := near_pk (z := M m) hδ
  obtain ⟨ρ, hρ, c1⟩ := k.piece hV
  obtain ⟨ρ', hρ', c2⟩ := k'.piece (by rw [hN]; exact hV)
  have hV' : ∀ᶠ t in 𝓝[<] m, M t ∈ pk ⁻¹' ball (pk (M m)) δ := nhdsWithin_le_nhds (hM.continuousAt.preimage_mem_nhds hV)
  obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ((k.line_mem d hc).and ((k.near ρ hρ).and hV'))
  obtain ⟨b, hb, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (k'.near ρ' hρ')
  obtain ⟨t, ht, u, hu, e1⟩ := hj a ha b hb
  obtain ⟨a1, a2, a3⟩ := h1 ht
  have a4 := h2 hu
  refine ⟨_, link (k.conn ρ) (k'.conn ρ') a2 (by rw [e1]; exact a4), ?_, ?_, ?_, ?_⟩
  · refine insert_subset a1 (union_subset ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩; exact (k.dom z hz.1).2
    · rintro _ ⟨z, hz, rfl⟩; exact (k'.dom z hz.1).2
  · rintro Z (rfl | hZ | hZ)
    · exact a3
    · exact c1 hZ
    · exact c2 hZ
  · exact k.freq hρ fun z hz => .inr (.inl hz)
  · exact k'.freq hρ' fun z hz => .inr (.inr hz)

end IGBlueprint.Lib.N53_2Fin
