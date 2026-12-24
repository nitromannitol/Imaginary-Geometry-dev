import IGBlueprint.Lib.N11_4SqhLkA

/-! # Node 11.4, the middle of a walk: the link after a part of the path

`lk_of`: the chord after a part of the path and the chord with the gate shut after the same part are linked, for each rest `T` of the path which touches the line
only as `Tc` says. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqd (Low Top cutPart Inn)
open IGBlueprint.Lib.N11_4Sqa (Lg Fr Sd arc bk)

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {Λ : ℂ → Sph} {h : SphereMap} {P : Set Sph} {Z : SphereMap} {u : Word}
  {P' : Set Sph} {Z' : SphereMap} {u' : Word} {ψ : SphereMap} {G : ℂ → Sph} {S : Set ℝ} {κ : ℝ → ℝ} {T : Set Sph}

theorem arc_lim {F : ℂ → Sph} (fc : ContinuousOn F long) (fu : MapsTo F Inn half) {z : ℂ} (hz : z ∈ arc 4) :
    ∃ l : Filter ℂ, l.NeBot ∧ (∀ᶠ z' in l, z' ∈ Inn ∧ z' ∈ arc 4) ∧ Tendsto F l (𝓝[half] F z) := by
  have e : (⟨4, z.im⟩ : ℂ) = z := Complex.ext hz.1.symm rfl
  have hne : (𝓝[Ioo (0 : ℝ) 1] z.im).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo (by norm_num)]; exact hz.2)
  have h1 : ∀ᶠ y in 𝓝[Ioo (0 : ℝ) 1] z.im, (⟨4, y⟩ : ℂ) ∈ Inn ∧ (⟨4, y⟩ : ℂ) ∈ arc 4 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨⟨fin_long (Ioo_subset_Icc_self hy), hy⟩, rfl, Ioo_subset_Icc_self hy⟩
  refine ⟨map (fun y : ℝ => (⟨4, y⟩ : ℂ)) (𝓝[Ioo (0 : ℝ) 1] z.im), hne.map _, eventually_map.2 h1, tendsto_map'_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · have h2 : Tendsto (fun y : ℝ => (⟨4, y⟩ : ℂ)) (𝓝[Ioo (0 : ℝ) 1] z.im) (𝓝[long] z) := tendsto_nhdsWithin_iff.2
      ⟨by have := (N11_4Sqa.ver_cont 4).tendsto z.im; rw [e] at this; exact this.mono_left nhdsWithin_le_nhds, h1.mono fun y hy => hy.1.1⟩
    exact (fc z (N11_4Sqa.arc_long N11_4Sqa.four_four hz)).tendsto.comp h2
  · exact h1.mono fun y hy => fu hy.1

namespace Bs
variable (H : Bs far N B δ g E Λ h P Z u P' Z' u')
include H

/-- The change of charts, the gate being left. -/
theorem cg_in (L : Lg G) (hG : EqOn (Z ∘ G) Λ long) (Q : Sd far (G '' arc 4) (G ⟨4, 1/2⟩) ψ S κ) (hψ : EqOn (Z ∘ ψ) (h ∘ Z') (closure half)) : Cg Λ h P Z Z' ψ where
  cont := Q.cht.cont
  inj := Q.cht.inj
  maps := Q.cht.up
  zero := Q.zero
  pic := hψ
  ord := fun v w x y h1 h2 h3 => sd_ord Q h1 h2 h3
  off := by
    rintro v x ho hn ⟨z, hz, e⟩
    have hzl := N11_4Sqa.arc_long N11_4Sqa.four_four hz
    have hGu : MapsTo G Inn half := fun p hp => L.up p ⟨hp.1.1, hp.2⟩
    have hGz : G z ∈ closure half := ((L.cont z hzl).mono N11_4Sqd.inn_long).mem_closure
      (closure_mono N11_4Sqd.rect_inn (N11_4Sqd.long_sub_closure hzl)) hGu
    have e1 : realPt x = G z := H.S.inj_off (real_cl x) hGz hn (e.symm.trans (hG hzl).symm)
    obtain ⟨l, hl, h1, h2⟩ := arc_lim L.cont hGu hz
    have h3 := ho.1.2 half self_mem_nhdsWithin
    rw [e1] at h3
    have h4 : ∀ᶠ z' in l, G z' ∈ ψ '' half := h2 h3
    obtain ⟨z', k1, k2⟩ := (h4.and h1).exists
    exact disjoint_left.1 Q.off k1 ⟨z', k2.2, rfl⟩

/-- The change of charts, the gate being hidden. -/
theorem cg_hid (hd : Disjoint (Λ '' Inn) (Z '' half)) {r : ℝ} (hr : 0 < r) (hψ : EqOn (Z ∘ N17_2Chart.aff r 0) (h ∘ Z') (closure half)) :
    Cg Λ h P Z Z' (N17_2Chart.aff r 0) where
  cont := (N7_3Fin.Emb.aff hr 0).cht.cont
  inj := (N7_3Fin.Emb.aff hr 0).cht.inj
  maps := (N7_3Fin.Emb.aff hr 0).cht.up
  zero := by rw [zero_real, aff_real, mul_zero]
  pic := hψ
  ord := fun v w x y h1 h2 h3 => aff_ord hr h1 h2 h3
  off := by
    rintro v x ho hn ⟨z, hz, e⟩
    obtain ⟨l, hl, h1, h2⟩ := arc_lim H.hL.cont H.hL.maps hz
    have h3 := H.S.nbr_off (real_cl x) hn
    rw [← e] at h3
    have h4 : ∀ᶠ z' in l, Λ z' ∈ Z '' half := h2 h3
    obtain ⟨z', k1, k2⟩ := (h4.and h1).exists
    exact disjoint_left.1 hd ⟨z', k2.1, rfl⟩ k1

/-- **The heights on the end of the gate** are those of the rail next to it. -/
theorem hgt {M : ℂ → Sph} (L : Lg G) (hG : EqOn (Z ∘ G) Λ long) (C : Cg Λ h P Z Z' ψ) (mc : ContinuousOn M long) (ml : MapsTo M long (closure half)) (mp : EqOn (ψ ∘ M) G long)
    (mr : ∀ y ∈ Icc (0 : ℝ) 1, (far = true → y ≠ 1/2) → ∃ v : ℝ, v ≠ 0 ∧ M ⟨4, y⟩ = realPt v) (mt : far = true → M ⟨4, 1/2⟩ = pole) (k : ℝ) :
    ∀ y ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, M ⟨4, y⟩ = realPt v → v ∉ u'.marks → ∀ x : ℝ, G ⟨0, rl y⟩ = realPt x → x ∉ u.marks ∧ u'.heights k v = u.heights k x := by
  obtain ⟨M', W⟩ := exists_new H.hv H.hs H.hL H.hT
  have eM : ∀ z ∈ long, Z' (M z) = M' z := fun z hz => H.hT.inj (H.S'.clm (ml hz)) (W.cl hz) (by
    have h1 : Z (ψ (M z)) = h (Z' (M z)) := C.pic (ml hz)
    have h2 : ψ (M z) = G z := mp hz
    rw [← h1, h2]
    exact (hG hz).trans (W.pic hz).symm)
  -- the rail in the old chart
  have rail : ∀ y : ℝ, ∀ x, G ⟨0, rl y⟩ = realPt x → x ∉ u.marks ∧ ∃ r, Λ ⟨0, rl y⟩ = realPt r ∧ Rc u E.before.d.w x r := by
    intro y x ex
    have hz : (⟨0, rl y⟩ : ℂ) ∈ long := ⟨by norm_num, by rcases rl_or y with k | k <;> rw [k] <;> norm_num⟩
    have e1 : Z (realPt x) = Λ ⟨0, rl y⟩ := by rw [← ex]; exact hG hz
    have hn : Z (realPt x) ∉ P := fun k => disjoint_left.1 H.off k (e1 ▸ ⟨_, hz, rfl⟩)
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [← zero_real] at hn; exact hn H.S.tip
    obtain ⟨s, hs⟩ := ray_or h0
    obtain ⟨r, hr, er, c, -, -⟩ := H.S.rd s x hs hn
    refine ⟨fun hm => ?_, r, e1.symm.trans er, s, hs, hr, c⟩
    obtain ⟨r', hr', er'⟩ := H.S.mark x hm hn
    exact H.hs.cuts.marks r' hr' ⟨_, hz, by rw [← H.hL.pic hz, ← er', e1]; rfl⟩
  have main : ∀ y ∈ Icc (0 : ℝ) 1, y ≠ 1/2 → ∀ v : ℝ, M ⟨4, y⟩ = realPt v → ∀ x : ℝ, G ⟨0, rl y⟩ = realPt x → Rc u' u v x := by
    intro y hy hn v ev x ex
    obtain ⟨-, r, er, R⟩ := rail y x ex
    have hz := fin_long hy
    obtain ⟨v', -, ev'⟩ := W.real _ hz (.inr (.inr rfl)) fun _ k => hn (congrArg Complex.im k)
    have e1 : Z' (realPt v) = realPt v' := by rw [← ev, eM _ hz, ev']
    have hP : Z' (realPt v) ∉ P' := fun k => by
      have h1 := (H.mem_iff (H.S'.clm (real_cl v))).2 k
      rw [← ev, eM _ hz] at h1
      exact disjoint_left.1 H.off h1 ⟨_, hz, (W.pic hz).symm⟩
    obtain ⟨v₀, h0, k0⟩ := mr y hy fun _ => hn
    rw [← rp_inj (ev.symm.trans k0)] at h0
    obtain ⟨s, hs⟩ := ray_or h0
    obtain ⟨v'', h1, e2, c, -, -⟩ := H.S'.rd s v hs hP
    obtain rfl := rp_inj (e2.symm.trans e1)
    exact (Rc.trans ⟨s, hs, h1, c⟩ (end_rd H.hv H.hs H.hL H.hT W hy hn ev' er)).trans R.symm
  intro y hy v ev hv x ex
  refine ⟨(rail y x ex).1, ?_⟩
  by_cases hn : y = 1/2
  · subst hn
    have hf : far = false := by
      by_contra hf
      rw [mt (by simpa using hf)] at ev; exact OnePoint.coe_ne_infty _ ev.symm
    have e0 : rl (1/2) = 0 := ite_eq_left le_rfl
    have hc : Tendsto (fun y : ℝ => M ⟨4, y⟩) (𝓝[Ioo (0 : ℝ) (1/2)] (1/2)) (𝓝 (realPt v)) := by
      rw [← ev]
      refine (mc _ (fin_long hy)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((N11_4Sqa.ver_cont 4).tendsto (1/2)).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with y hy using fin_long ⟨hy.1.le, by linarith [hy.2]⟩
    have hb : (𝓝[Ioo (0 : ℝ) (1/2)] (1/2)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo (by norm_num)]; exact ⟨by norm_num, le_rfl⟩)
    obtain ⟨V, hV, -, hVr⟩ := real_nhds (Filter.inter_mem (Rc.near H.S'.word hv) ((N4_5J.marks_fin u').isClosed.isOpen_compl.mem_nhds hv))
    have h4 : ∀ᶠ y in 𝓝[Ioo (0 : ℝ) (1/2)] (1/2), M ⟨4, y⟩ ∈ V := hc hV
    obtain ⟨y₁, k1, k2⟩ := (h4.and self_mem_nhdsWithin).exists
    have hy₁ : y₁ ∈ Icc (0 : ℝ) 1 := ⟨k2.1.le, by linarith [k2.2]⟩
    obtain ⟨v₁, -, ev₁⟩ := mr y₁ hy₁ fun h => absurd h (by rw [hf]; simp)
    have k3 := hVr v₁ (ev₁ ▸ k1)
    have e1 : rl y₁ = 0 := ite_eq_left k2.2.le
    exact (k3.1.symm.trans (main y₁ hy₁ k2.2.ne v₁ ev₁ x (by rw [e1]; rw [e0] at ex; exact ex))).hgt H.S'.word H.S.word hv (rail _ x ex).1 k
  · exact (main y hy hn v ev x ex).hgt H.S'.word H.S.word hv (rail y x ex).1 k

/-- How the rest `T` of the path touches the line. -/
structure _root_.IGBlueprint.Lib.N11_4Sqh.Tc (d : ChordData) (P : Set Sph) (Z : SphereMap) (T : Set Sph) : Prop where
  thin : ∀ x y : ℝ, x < y → ∃ z ∈ Ioo x y, (d.f ∘ Z) (realPt z) ∉ T
  tip : ∀ x : ℝ, realPt x ∈ closure (half ∩ (d.f ∘ Z) ⁻¹' T) → Z (realPt x) ∈ P → x = 0
  firm : ∀ x : ℝ, realPt x ∈ closure (half ∩ (d.f ∘ Z) ⁻¹' T) → Z (realPt x) ∉ P → ∀ s : Side, ∀ y ∈ s.ray, y ∈ d.w.marks → Z (realPt x) = realPt y →
    ¬ ∀ᶠ r in 𝓝 |y|, d.w.cum s r = d.w.cum s |y|

theorem lk_core (k : ℝ) (C : Cg Λ h P Z Z' ψ) (hT : Tc E.before.d P Z T) {G M : ℂ → Sph}
    (old : ∀ v : ℝ, (g '' rect ⊆ (E.before.d.f ∘ Z) '' half ∧ ∃ y ∈ Icc (0 : ℝ) 1, M ⟨4, y⟩ = realPt v) ∨
      ((g '' rect ⊆ (E.before.d.f ∘ Z) '' half → ∀ y ∈ Icc (0 : ℝ) 1, M ⟨4, y⟩ ≠ realPt v) ∧ ∃ x, Old ψ v x))
    (gate : g '' rect ⊆ (E.before.d.f ∘ Z) '' half → Gt k g far ⟨u, E.before.d.f ∘ Z⟩ ⟨u', E.alt.d.f ∘ Z'⟩ ψ G M) :
    Lk k g far E.alt.d.region ⟨u, E.before.d.f ∘ Z⟩ ⟨u', E.alt.d.f ∘ Z'⟩ T ψ G M := by
  have G0 := good_of H.hv false
  have G1 := good_of H.hv true
  have epic : ∀ p ∈ closure half, E.before.d.f (Z (ψ p)) = E.alt.d.f (Z' p) := fun p hp => by
    rw [show Z (ψ p) = h (Z' p) from C.pic hp]; exact H.hT.pic (H.S'.clm hp)
  have r1 : (E.before.d.f ∘ Z) '' half ⊆ E.before.d.region := by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, H.S.maps hp, rfl⟩
  have r2 : (E.alt.d.f ∘ Z') '' half ⊆ E.alt.d.region := by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, H.S'.maps hp, rfl⟩
  have ea := comp_ext G0.2.1 G0.2.2 H.S.ext H.S.upH
  have eb := comp_ext G1.2.1 G1.2.2 H.S'.ext H.S'.upH
  refine
    { ea := ea
      ha := r1.trans G0.2.2
      eb := eb
      hb := r2.trans G1.2.2
      cont := C.cont
      inj := C.inj
      maps := C.maps
      pic := fun p hp => epic p (subset_closure hp)
      zero := C.zero
      region := ?_
      old := old
      ord := C.ord
      heq := fun v x ho h1 h2 => C.heq H k ho h1 h2
      mrk := fun v x ho h1 h2 h3 => ?_
      thin := hT.thin
      gate := gate }
  · show (E.alt.d.f ∘ Z') '' half = E.alt.d.region ∩ (E.before.d.f ∘ Z) '' half
    apply subset_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨r2 ⟨p, hp, rfl⟩, ψ p, C.maps hp, epic p (subset_closure hp)⟩
    · rintro _ ⟨⟨p₁, h1, rfl⟩, p₂, h2, e⟩
      have e1 : E.before.d.f (h p₁) = E.alt.d.f p₁ := H.hT.pic (subset_closure h1)
      have e2 : Z p₂ = h p₁ := N11_4Sqd.inj_f H.hv false (H.S.maps h2) (H.hup h1) (e.trans e1.symm)
      obtain ⟨p₃, h3, e3⟩ := H.im_eq.symm.subset ⟨⟨p₂, h2, e2⟩, H.hT.image ▸ ⟨p₁, h1, rfl⟩⟩
      exact ⟨p₃, h3, by rw [← e1, ← e3]; exact (H.hT.pic (H.S'.clm (subset_closure h3))).symm⟩
  · by_cases hP : Z (realPt x) ∈ P
    · obtain rfl := hT.tip x h3 hP
      have := C.inj (real_cl v) N11_4.zero_mem_closure_half (ho.1.1.trans (zero_real.symm.trans C.zero.symm))
      rw [zero_real] at this
      exact h1 (rp_inj this ▸ marks_zero u')
    · obtain ⟨s, y, hy, hm, ey, hc⟩ := C.mark H ho h1 h2 hP
      exact hT.firm x h3 hP s y hy hm ey hc

/-- **The link after a part of the path.** -/
theorem lk_of (k : ℝ) (hT : Tc E.before.d P Z T) : (g '' rect ⊆ (E.before.d.f ∘ Z) '' half ∨ Disjoint (g '' rect) ((E.before.d.f ∘ Z) '' half)) ∧
    ∃ ψ G M, Lk k g far E.alt.d.region ⟨u, E.before.d.f ∘ Z⟩ ⟨u', E.alt.d.f ∘ Z'⟩ T ψ G M := by
  have eg : ∀ z ∈ rect, E.before.d.f (Λ z) = g z := fun z hz => H.hL.pic (N11_4Scw.rect_sub_long hz)
  rcases H.hid_or with hi | hd
  · obtain ⟨G, ψ, S, κ, L, hG, Q, hψ, im⟩ := psi_in H hi
    have C := H.cg_in L hG Q hψ
    have hin : g '' rect ⊆ (E.before.d.f ∘ Z) '' half := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨p, hp, e⟩ := hi ⟨z, N11_4Sqd.rect_inn hz, rfl⟩
      exact ⟨p, hp, by rw [← eg z hz, ← e]; rfl⟩
    refine ⟨.inl hin, ψ, G, bk ψ G, H.lk_core k C hT (fun v => ?_) fun _ => ?_⟩
    · rcases bk_old L Q im v with h | h
      · exact .inl ⟨hin, h⟩
      · exact .inr ⟨fun _ => h.1, h.2⟩
    · have mr : ∀ y ∈ Icc (0 : ℝ) 1, (far = true → y ≠ 1/2) → ∃ v : ℝ, v ≠ 0 ∧ bk ψ G ⟨4, y⟩ = realPt v := fun y hy hn =>
        bk_real L Q im (fin_long hy) (.inr (.inr rfl)) fun hf k => hn hf (congrArg Complex.im k)
      exact
        { gc := L.cont
          gi := L.inj
          gp := fun z hz => (congrArg E.before.d.f (hG hz)).trans (H.hL.pic hz)
          gu := fun z hz => L.up z (N11_4Sqa.rect_strip hz)
          gr := fun z hz hb => L.line z hz hb
          mc := bk_cont L Q im
          mi := bk_inj L Q im
          mp := bk_eq L Q im
          mu := bk_up L Q im
          mr := fun z hz hb hn => bk_real L Q im hz hb fun _ => hn
          mf := fun hf => mr (1/2) (by norm_num) fun h => absurd h (by rw [hf]; simp)
          mt := bk_far L Q im
          hgt := H.hgt L hG C (bk_cont L Q im) (fun z hz => bk_cl L Q im hz) (bk_eq L Q im) mr (bk_far L Q im) k }
  · obtain ⟨r, hr, hψ⟩ := psi_hid H hd
    have C := H.cg_hid hd hr hψ
    have hout : Disjoint (g '' rect) ((E.before.d.f ∘ Z) '' half) := by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
      have e1 := N11_4Sqd.inj_f H.hv false (H.S.maps hp) (H.hL.maps (N11_4Sqd.rect_inn hz)) (e.trans (eg z hz).symm)
      exact disjoint_left.1 hd ⟨z, N11_4Sqd.rect_inn hz, rfl⟩ ⟨p, hp, e1⟩
    have hn : ¬ g '' rect ⊆ (E.before.d.f ∘ Z) '' half := fun h => by
      obtain ⟨p, hp⟩ := rect_ne g
      exact disjoint_left.1 hout hp (h hp)
    exact ⟨.inr hout, _, fun _ => pole, fun _ => pole, H.lk_core k C hT (fun v => .inr ⟨fun h => absurd h hn, _, aff_old hr v⟩) fun h => absurd h hn⟩

end Bs
end IGBlueprint.Lib.N11_4Sqh
