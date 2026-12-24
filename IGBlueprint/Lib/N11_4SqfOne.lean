import IGBlueprint.Lib.N11_4SqfRdg

/-! # Node 11.4, the middle of a walk, `RecStep`: one word, the end -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqb IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z z' : Pt} {γ γ' : Fin 3 → ℂ → Sph} {d d' : ChordData}

theorem trc_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont c)).isClosed

theorem Lst.real_cont (l : Lst Φ z γ d) : Continuous fun w : ℝ => d.f (realPt w) :=
  l.cl.good.2.1.2.comp_continuous realPt_cont Stp.real_cl

/-- **Off the gates** the readings are the same. -/
theorem Two.reads (h : Two Φ N₀ B₀ z z' γ γ' d d') {s : Side} {v : ℝ} (hv : v ∈ s.ray) (hn : v ∉ d.w.marks ∪ d'.w.marks)
    (hG : d.f (realPt v) ∉ gts (used z γ)) : d.w.cum s |v| = d'.w.cum s |v| := by
  obtain ⟨R, D⟩ := h.l.cl.dn
  obtain ⟨R', D'⟩ := h.l'.cl.dn
  have ee : ∀ w : ℝ, d.f (realPt w) = d'.f (realPt w) := fun w => h.chart (Stp.real_cl w)
  have clm : ∀ w : ℝ, d.f (realPt w) ∈ closure d.region := fun w => h.l.cl_mem (Stp.real_cl w)
  have e1 : ∀ᶠ w in 𝓝 v, d.f (realPt w) ∉ gts (used z γ) := h.l.real_cont.continuousAt.eventually (h.l.gts_closed.isOpen_compl.mem_nhds hG)
  obtain ⟨a, b, ⟨h1, h2⟩, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((near_const ((N4_1.marks_finite d.w).union (N4_1.marks_finite d'.w)) hv hn).and e1)
  have cW : ∀ y, IsClosed (wal Φ y) := fun y => trc_closed _
  obtain ⟨a', b', h4, h5, h6, h7⟩ := split h.l.real_cont (z.P.trace :: wal Φ z.y :: wal Φ z'.y :: (wnd Φ Φ.a)ᶜ :: rset Φ) (fun K hK => by
    simp only [List.mem_cons] at hK
    rcases hK with rfl | rfl | rfl | rfl | hK
    · exact trc_closed _
    · exact cW _
    · exact cW _
    · exact (N10_9Fin.isOpen_near _ _).isClosed_compl
    · exact rset_closed Φ K (by simpa [rset] using hK)) (h1.trans h2)
  have sub : ∀ w ∈ Ioo a' b', w ∈ Ioo a b := fun w hw => ⟨h4.trans_lt hw.1, hw.2.trans_le h6⟩
  have kP := h7 z.P.trace (by simp)
  have kW := h7 (wal Φ z.y) (by simp)
  have kW' := h7 (wal Φ z'.y) (by simp)
  have kN := h7 (wnd Φ Φ.a)ᶜ (by simp)
  have kr : ∀ w ∈ Ioo a' b', ∀ w' ∈ Ioo a' b', rdg Φ (d.f (realPt w)) = rdg Φ (d.f (realPt w')) := fun w hw w' hw' =>
    rdg_sets Φ fun K hK => h7 K (by simp [hK]) w hw w' hw'
  have ray : ∀ w ∈ Ioo a' b', w ∈ s.ray := fun w hw => (h3 (sub w hw)).1.1
  have off : ∀ w ∈ Ioo a' b', d.f (realPt w) ∉ gts (used z γ) := fun w hw => (h3 (sub w hw)).2
  have off' : ∀ w ∈ Ioo a' b', d'.f (realPt w) ∉ gts (used z' γ') := fun w hw => by rw [← h.gts_eq, ← ee]; exact off w hw
  have c1 : ∀ w ∈ Ioo a' b', d.w.cum s |w| = d.w.cum s |v| := fun w hw =>
    cum_const h.l.cl.good.1.1 s fun m hm => ((h3 (sub w hw)).1.2.2 m (.inl hm)).symm
  have c2 : ∀ w ∈ Ioo a' b', d'.w.cum s |w| = d'.w.cum s |v| := fun w hw =>
    cum_const h.l'.cl.good.1.1 s fun m hm => ((h3 (sub w hw)).1.2.2 m (.inr hm)).symm
  obtain ⟨w, hw, hb⟩ := ((Ioo_infinite h5).sdiff ((bad_fin D).union (bad_fin D'))).nonempty
  rw [mem_union, not_or] at hb
  have w0 := ray_ne (ray w hw)
  obtain ⟨x, hx⟩ := D.ex w w0 (off w hw)
  obtain ⟨x', hx'⟩ := D'.ex w w0 (off' w hw)
  obtain ⟨x0, -, p1, t, t1, t2, t3⟩ := D.pair x w hx
  obtain ⟨x0', -, p1', t', t1', t2', t3'⟩ := D'.pair x' w hx'
  obtain rfl := N8_1Fin.mem_ray_unique t2 (ray w hw)
  obtain rfl := N8_1Fin.mem_ray_unique t2' (ray w hw)
  have nm : x ∉ z.d.w.marks := fun k => hb.1 ⟨x, k, hx⟩
  have nm' : x' ∉ z'.d.w.marks := fun k => hb.2 ⟨x', k, hx'⟩
  rw [← ee w] at p1'
  rw [← c1 w hw, ← c2 w hw]
  have B := real_bdr h.r x0
  rw [p1] at B
  have V := Readings_univ h.r h.i
  have V' := Readings_univ h.r' h.i'
  by_cases hX : d.f (realPt w) ∈ z.x.openTrace
  · rw [← t3, ← t3', V.mid _ x t1 (mem_univ _) (p1 ▸ hX), V'.mid _ x' t1' (mem_univ _) (p1' ▸ h.sub_x (clm w) hX)]
  have hor := bdr_wp h.r B hX
  have mP := h.mem_P (clm w)
  by_cases hP : d.f (realPt w) ∈ z.P.trace
  · by_cases hW : d.f (realPt w) ∈ wal Φ z.y ∨ d.f (realPt w) ∈ wal Φ z'.y
    · have aP : ∀ u ∈ Ioo a' b', d.f (realPt u) ∈ z.P.trace := fun u hu => (kP w hw u hu).1 hP
      have aN : d.f (realPt w) ∈ wnd Φ Φ.a → ∀ u ∈ Ioo a' b', d.f (realPt u) ∈ wnd Φ Φ.a := fun k u hu => by
        by_contra q; exact (kN u hu w hw).1 q k
      have two : d.f (realPt w) ∈ wal Φ z.y ∧ d.f (realPt w) ∈ wal Φ z'.y := by
        rcases hW with k | k
        · refine ⟨k, (h.sub_W (clm w) k).resolve_right fun ⟨q1, q2, _⟩ => ?_⟩
          exact no_run h.r q1 D h5 (fun u hu => ⟨ray_ne (ray u hu), off u hu⟩) (aN q2) fun u hu => ⟨aP u hu, (kW w hw u hu).1 k⟩
        · refine ⟨(h.symm.sub_W (h.region ▸ clm w) k).resolve_right fun ⟨q1, q2, _⟩ => ?_, k⟩
          refine no_run h.r' q1 D' h5 (fun u hu => ⟨ray_ne (ray u hu), off' u hu⟩) (fun u hu => ee u ▸ aN q2 u hu) fun u hu => ?_
          rw [← ee u]
          exact ⟨(h.mem_P (clm u)).1 (aP u hu), (kW' w hw u hu).1 k⟩
      rw [c1 w hw, c2 w hw, both_val h.r h.i D h5 (fun u hu => ⟨ray u hu, off u hu⟩) (fun u hu => ⟨aP u hu, (kW w hw u hu).1 two.1⟩) c1 fun u hu => kr u hu w hw,
        both_val h.r' h.i' D' h5 (fun u hu => ⟨ray u hu, off' u hu⟩)
          (fun u hu => by rw [← ee u]; exact ⟨(h.mem_P (clm u)).1 (aP u hu), (kW' w hw u hu).1 two.2⟩) c2 fun u hu => by rw [← ee u]; exact kr u hu w hw]
    · rw [not_or] at hW
      rw [← t3, ← t3', V.path _ x t1 (mem_univ _) (p1 ▸ hP) (p1 ▸ hW.1), V'.path _ x' t1' (mem_univ _) (p1' ▸ mP.1 hP) (p1' ▸ hW.2)]
  · have hW := hor.resolve_right hP
    have hW' := (h.sub_W (clm w) hW).resolve_right fun k => hP k.2.2
    rw [← t3, ← t3', V.flank _ x t1 nm (mem_univ _) (p1 ▸ hW) (p1 ▸ hP), V'.flank _ x' t1' nm' (mem_univ _) (p1' ▸ hW') (p1' ▸ fun k => hP (mP.2 k)), p1, p1']

/-- **One word.** -/
theorem Two.word (h : Two Φ N₀ B₀ z z' γ γ' d d') : d.w = d'.w := by
  have fin := (N4_1.marks_finite d.w).union (N4_1.marks_finite d'.w)
  refine tight_eq h.l.cl.good.1.1 h.l'.cl.good.1.1 h.l.word h.l'.word fin fun s v hv hn => ?_
  have mk : ∀ {z : Pt} {γ : Fin 3 → ℂ → Sph} {d : ChordData}, Lst Φ z γ d → ∀ m ∈ d.w.marks, m ≠ 0 → ∀ j, Act j z → d.f (realPt m) ∈ γ j '' long →
      ∃ i, Act i z ∧ d.f (realPt m) = γ i ⟨4, 1/2⟩ := fun {z γ d} l m hm h0 j hj hk => by
    rcases l.cl.marks m hm h0 with ⟨u, hu, -, e⟩ | ⟨_, ⟨i, hi, rfl⟩, e⟩
    · exact absurd (e ▸ hk) (l.offM j hj u hu)
    · exact ⟨i, hi, e⟩
  obtain ⟨w, hw, hwn, hwC, hwm⟩ := escape (f := d.f) h.l.cl.good.2.1.2 (ι := {j // Act j z}) (C := fun j => γ j '' long) (tip := fun j => γ j ⟨4, 1/2⟩)
    (fun j => h.l.closed j j.2) (fun i j hij => h.l.dis i j i.2 j.2 fun e => hij (Subtype.ext e)) (fun j => ⟨_, tip_long, rfl⟩) fin
    (fun j => by have := h.l.offL j j.2; rw [← h.l.cl.lau] at this; exact this)
    (fun m hm h0 j hk => by
      rcases hm with hm | hm
      · obtain ⟨i, hi, e⟩ := mk h.l m hm h0 j j.2 hk
        exact ⟨⟨i, hi⟩, e⟩
      · have e0 : d.f (realPt m) = d'.f (realPt m) := h.chart (Stp.real_cl m)
        obtain ⟨i, hi, e⟩ := mk h.l' m hm h0 j ((h.act j).1 j.2) (by rw [← e0, ← (h.gate j j.2).image_eq]; exact hk)
        exact ⟨⟨i, (h.act i).2 hi⟩, by rw [e0, e]; exact (h.gate i ((h.act i).2 hi) tip_long).symm⟩)
    ⟨⟨2, act_two z⟩, h.l.goal⟩ (fun j => h.l.cl.tu (γ j) ⟨j, j.2, rfl⟩) hv hn
  have hG : d.f (realPt w) ∉ gts (used z γ) := fun k => by
    obtain ⟨j, hj, k⟩ := (used_gts z γ).1 k
    exact hwC ⟨j, hj⟩ k
  rw [cum_const h.l.cl.good.1.1 s fun m hm => hwm m (.inl hm), cum_const h.l'.cl.good.1.1 s fun m hm => hwm m (.inr hm)]
  exact h.reads hw hwn hG

end IGBlueprint.Lib.N11_4Sqf
