import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N14_1Det

/-!
# Node 11.1, `Finish`, part B: paths which follow each other

Two charts `c`, `c'` of the same compact set `Q` and two paths `γ`, `γ'`, injective before their ends. As long as
`γ` misses the wall `W`, the path `γ'` follows it, and conversely. `follow`: this also holds up to the end of the
path, with the same end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_1FinFin

open IGBlueprint

local notation "I" => unitInterval

/-- `γ'` follows `γ` up to the time `u`. -/
structure Along (Q : Set Sph) (c c' : Sph → Sph) (γ γ' : ℝ → Sph) (φ : ℝ → ℝ) (u : ℝ) : Prop where
  zero : φ 0 = 0
  mono : StrictMonoOn φ (Icc 0 u)
  cont : ContinuousOn φ (Icc 0 u)
  same : ∀ v ∈ Icc 0 u, ∃ q ∈ Q, c q = γ v ∧ c' q = γ' (φ v)

/-- One of the two paths in its chart. -/
structure Leg (Q : Set Sph) (c : Sph → Sph) (W X : Set Sph) (γ : ℝ → Sph) : Prop where
  cont : ContinuousOn c Q
  inj : InjOn c Q
  wall : IsClosed W
  sub : W ⊆ X
  path : ContinuousOn γ I
  simple : InjOn γ (Ico 0 1)
  stay : ∀ u ∈ I, (∀ v ∈ I, v < u → γ v ∉ W) → ∀ v ∈ Icc 0 u, γ v ∈ c '' Q

/-- `γ'` follows `γ` before the wall. -/
def Fw (Q : Set Sph) (c c' : Sph → Sph) (W : Set Sph) (γ γ' : ℝ → Sph) : Prop :=
  ∀ u ∈ Ico (0 : ℝ) 1, (∀ v ∈ Icc 0 u, γ v ∉ W) → ∃ φ, Along Q c c' γ γ' φ u ∧ φ u < 1

variable {Q : Set Sph} {c c' : Sph → Sph} {W W' X X' : Set Sph} {γ γ' : ℝ → Sph}

theorem Along.pos {φ : ℝ → ℝ} {u : ℝ} (h : Along Q c c' γ γ' φ u) {v : ℝ} (hv : v ∈ Icc 0 u) : 0 ≤ φ v := by
  rw [← h.zero]
  exact h.mono.monotoneOn ⟨le_rfl, hv.1.trans hv.2⟩ hv hv.1

theorem Along.le {φ : ℝ → ℝ} {u : ℝ} (h : Along Q c c' γ γ' φ u) {v : ℝ} (hv : v ∈ Icc 0 u) : φ v ≤ φ u :=
  h.mono.monotoneOn hv ⟨hv.1.trans hv.2, le_rfl⟩ hv.2

theorem Along.surj {φ : ℝ → ℝ} {u : ℝ} (h : Along Q c c' γ γ' φ u) (hu : 0 ≤ u) {w : ℝ}
    (hw : w ∈ Icc 0 (φ u)) : ∃ v ∈ Icc 0 u, φ v = w :=
  intermediate_value_Icc hu h.cont (by rwa [h.zero])

/-- **The end of the path.** -/
theorem follow_end (hQ : IsCompact Q) (h : Leg Q c W X γ) (h' : Leg Q c' W' X' γ')
    (eW : ∀ q ∈ Q, c q ∈ W ↔ c' q ∈ W') (f : Fw Q c c' W γ γ') (f' : Fw Q c' c W' γ' γ)
    (hm : ∀ v ∈ I, γ v ∉ W) : ∃ φ, Along Q c c' γ γ' φ 1 ∧ φ 1 = 1 := by
  have hsub : ∀ u ∈ Ico (0 : ℝ) 1, Icc 0 u ⊆ Ico (0 : ℝ) 1 := fun u hu v hv => ⟨hv.1, hv.2.trans_lt hu.2⟩
  have hf : ∀ u : Ico (0 : ℝ) 1, ∃ φ, Along Q c c' γ γ' φ u ∧ φ u < 1 := fun u =>
    f u u.2 fun v hv => hm v (Ico_subset_Icc_self (hsub u u.2 hv))
  choose φ hφ hφ1 using hf
  classical
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ, e = fun v => if h : v ∈ Ico (0 : ℝ) 1 then φ ⟨v, h⟩ v else 1 := ⟨_, rfl⟩
  -- the clocks agree
  have hee : ∀ (u : Ico (0 : ℝ) 1), ∀ v ∈ Icc 0 (u : ℝ), φ u v = e v := by
    intro u v hv
    have hv1 := hsub u u.2 hv
    have hvv : v ∈ Icc 0 v := ⟨hv.1, le_rfl⟩
    rw [he]
    beta_reduce
    rw [dite_eq_left hv1]
    obtain ⟨q, hq, a1, a2⟩ := (hφ u).same v hv
    obtain ⟨q', hq', b1, b2⟩ := (hφ ⟨v, hv1⟩).same v hvv
    have : q = q' := h.inj hq hq' (a1.trans b1.symm)
    subst this
    exact h'.simple ⟨(hφ u).pos hv, ((hφ u).le hv).trans_lt (hφ1 u)⟩
      ⟨(hφ ⟨v, hv1⟩).pos hvv, hφ1 ⟨v, hv1⟩⟩ (a2.symm.trans b2)
  have hself : ∀ v ∈ Ico (0 : ℝ) 1, v ∈ Icc 0 v := fun v hv => ⟨hv.1, le_rfl⟩
  have e0 : e 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    rw [← hee ⟨0, h0⟩ 0 (hself 0 h0)]
    exact (hφ _).zero
  have e1 : e 1 = 1 := by rw [he]; simp
  have elt : ∀ v ∈ Ico (0 : ℝ) 1, e v < 1 := fun v hv => by
    rw [← hee ⟨v, hv⟩ v (hself v hv)]; exact hφ1 _
  have epos : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ e v := fun v hv => by
    rw [← hee ⟨v, hv⟩ v (hself v hv)]; exact (hφ _).pos (hself v hv)
  have esm : StrictMonoOn e (Ico 0 1) := fun v hv w hw hvw => by
    rw [← hee ⟨w, hw⟩ v ⟨hv.1, hvw.le⟩, ← hee ⟨w, hw⟩ w (hself w hw)]
    exact (hφ _).mono ⟨hv.1, hvw.le⟩ (hself w hw) hvw
  have esame : ∀ v ∈ Ico (0 : ℝ) 1, ∃ q ∈ Q, c q = γ v ∧ c' q = γ' (e v) := fun v hv => by
    rw [← hee ⟨v, hv⟩ v (hself v hv)]; exact (hφ _).same v (hself v hv)
  have hmid : ∀ v ∈ Ico (0 : ℝ) 1, (v + 1) / 2 ∈ Ico (0 : ℝ) 1 ∧ v < (v + 1) / 2 := fun v hv =>
    ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, by linarith [hv.2]⟩
  have econt : ContinuousOn e (Ico 0 1) := by
    intro v hv
    obtain ⟨h1, h2⟩ := hmid v hv
    have h3 : ContinuousOn e (Icc 0 ((v + 1) / 2)) :=
      (hφ ⟨_, h1⟩).cont.congr fun w hw => (hee ⟨_, h1⟩ w hw).symm
    refine (h3 v ⟨hv.1, h2.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2)] with w h4 h5
    exact ⟨h4.1, le_of_lt h5⟩
  -- the limit of the clock
  have hbdd : BddAbove (e '' Ioo 0 1) := ⟨1, by
    rintro _ ⟨v, hv, rfl⟩
    exact (elt v (Ioo_subset_Ico_self hv)).le⟩
  obtain ⟨L, hL⟩ : ∃ L, L = sSup (e '' Ioo 0 1) := ⟨_, rfl⟩
  have hlim : Tendsto e (𝓝[<] 1) (𝓝 L) := by
    rw [hL]
    exact MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 one_pos)
      (esm.monotoneOn.mono Ioo_subset_Ico_self) hbdd
  have hltL : ∀ v ∈ Ico (0 : ℝ) 1, e v < L := fun v hv => by
    obtain ⟨h1, h2⟩ := hmid v hv
    refine (esm hv h1 h2).trans_le ?_
    rw [hL]
    exact le_csSup hbdd ⟨_, ⟨hv.1.trans_lt h2, h1.2⟩, rfl⟩
  have hL1 : L ≤ 1 := by
    rw [hL]
    refine csSup_le ((nonempty_Ioo.2 one_pos).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (elt v (Ioo_subset_Ico_self hv)).le
  have h00 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hL0 : 0 < L := e0 ▸ hltL 0 h00
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ v ∈ I, γ v ∈ c '' Q := h.stay 1 h1I fun v hv _ => hm v hv
  have hend : c' (InverseOn c Q (γ 1)) = γ' L := by
    have hj : ContinuousOn (InverseOn c Q) (c '' Q) := N14_1.continuousOn_inverseOn hQ h.cont h.inj
    have h1 : ContinuousOn (c' ∘ InverseOn c Q ∘ γ) I :=
      h'.cont.comp (hj.comp h.path hin) fun v hv => (N14_1.inverseOn_spec (hin v hv)).1
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[I] 1 := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one' ℝ)]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have h2 := (h1 1 h1I).mono_left hle
    have h3 : Tendsto (γ' ∘ e) (𝓝[<] 1) (𝓝 (γ' L)) := by
      refine (h'.path L ⟨hL0.le, hL1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
      exact ⟨epos v (Ioo_subset_Ico_self hv), (elt v (Ioo_subset_Ico_self hv)).le⟩
    refine tendsto_nhds_unique (h2.congr' ?_) h3
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
    obtain ⟨q, hq, a1, a2⟩ := esame v (Ioo_subset_Ico_self hv)
    have h4 := N14_1.inverseOn_spec (hin v (Ioo_subset_Icc_self hv))
    have h5 : InverseOn c Q (γ v) = q := h.inj h4.1 hq (h4.2.trans a1.symm)
    show c' (InverseOn c Q (γ v)) = γ' (e v)
    rw [h5, a2]
  have hq1 := N14_1.inverseOn_spec (hin 1 h1I)
  have hendW : γ' L ∉ W' := by
    rw [← hend, ← eW _ hq1.1, hq1.2]
    exact hm 1 h1I
  -- the second path does not go on
  have hLe : L = 1 := by
    by_contra hne
    have hlt : L < 1 := lt_of_le_of_ne hL1 hne
    have hopen : ∀ᶠ w in 𝓝[I] L, γ' w ∉ W' :=
      (h'.path L ⟨hL0.le, hL1⟩).eventually (h'.wall.isOpen_compl.mem_nhds hendW)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hopen
    obtain ⟨L', h1, h2⟩ := exists_between (lt_min hlt (lt_add_of_pos_right L hε))
    have hL'1 : L' < 1 := h2.trans_le (min_le_left _ _)
    have hL'ε : L' < L + ε := h2.trans_le (min_le_right _ _)
    obtain ⟨ψ, hψ, hψ1⟩ := f' L' ⟨hL0.le.trans h1.le, hL'1⟩ fun w hw => by
      rcases lt_or_ge w L with hwL | hwL
      · rw [hL] at hwL
        obtain ⟨_, ⟨v1, hv1, rfl⟩, hwv⟩ := exists_lt_of_lt_csSup ((nonempty_Ioo.2 one_pos).image _) hwL
        have hv1' := Ioo_subset_Ico_self hv1
        obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hv1.1.le (econt.mono (hsub v1 hv1'))
          (show w ∈ Icc (e 0) (e v1) by rw [e0]; exact ⟨hw.1, hwv.le⟩)
        obtain ⟨q, hq, a1, a2⟩ := esame v (hsub v1 hv1' hv)
        rw [← a2, ← eW q hq, a1]
        exact hm v (Ico_subset_Icc_self (hsub v1 hv1' hv))
      · refine hball ⟨?_, hw.1, hw.2.trans hL'1.le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hw.2]
    have hLm : L ∈ Icc 0 L' := ⟨hL0.le, h1.le⟩
    have hψL : ψ L < 1 := (hψ.le hLm).trans_lt hψ1
    have hback : ∀ v ∈ Ico (0 : ℝ) 1, v ≤ ψ L := fun v hv => by
      have hev : e v ∈ Icc 0 L' := ⟨epos v hv, (hltL v hv).le.trans h1.le⟩
      obtain ⟨q, hq, a1, a2⟩ := hψ.same _ hev
      obtain ⟨q', hq', b1, b2⟩ := esame v hv
      have hqq : q = q' := h'.inj hq hq' (a1.trans b2.symm)
      subst hqq
      have h5 : ψ (e v) = v := h.simple ⟨hψ.pos hev, (hψ.le hev).trans_lt hψ1⟩ hv (a2.symm.trans b1)
      rw [← h5]
      exact hψ.mono.monotoneOn hev hLm (hltL v hv).le
    have hψ0 : 0 ≤ ψ L := hψ.pos hLm
    linarith [hback ((ψ L + 1) / 2) ⟨by linarith, by linarith⟩]
  rw [hLe] at hlim hend
  have hcase : ∀ v ∈ I, v ∈ Ico (0 : ℝ) 1 ∨ v = 1 := fun v hv =>
    hv.2.lt_or_eq.imp (fun h => ⟨hv.1, h⟩) id
  refine ⟨e, ⟨e0, ?_, ?_, ?_⟩, e1⟩
  · intro v hv w hw hvw
    rcases hcase w hw with h1 | rfl
    · exact esm ⟨hv.1, hvw.trans h1.2⟩ h1 hvw
    · rw [e1]; exact elt v ⟨hv.1, hvw⟩
  · intro v hv
    rcases hcase v hv with h1 | rfl
    · refine (econt v h1).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1.2)] with w h4 h5
      exact ⟨h4.1, h5⟩
    · have h2 : ContinuousWithinAt e (insert 1 (Iio 1)) 1 := by
        rw [continuousWithinAt_insert_self]
        show Tendsto e _ (𝓝 (e 1))
        rw [e1]; exact hlim
      refine h2.mono fun w hw => ?_
      rcases hw.2.lt_or_eq with h3 | h3
      · exact Or.inr h3
      · exact Or.inl h3
  · intro v hv
    rcases hcase v hv with h1 | rfl
    · exact esame v h1
    · exact ⟨_, hq1.1, hq1.2, by rw [e1]; exact hend⟩

/-- **The second path follows the first one before the wall, with the same end.** -/
theorem follow (hQ : IsCompact Q) (h : Leg Q c W X γ) (h' : Leg Q c' W' X' γ')
    (eW : ∀ q ∈ Q, c q ∈ W ↔ c' q ∈ W') (f : Fw Q c c' W γ γ') (f' : Fw Q c' c W' γ' γ)
    {u : ℝ} (hu : u ∈ I) (hm : ∀ v ∈ Icc 0 u, γ v ∉ W) :
    ∃ φ, Along Q c c' γ γ' φ u ∧ φ u ≤ 1 ∧ (u = 1 → φ u = 1) := by
  rcases hu.2.lt_or_eq with h1 | rfl
  · obtain ⟨φ, h2, h3⟩ := f u ⟨hu.1, h1⟩ hm
    exact ⟨φ, h2, h3.le, fun h => absurd h h1.ne⟩
  · obtain ⟨φ, h2, h3⟩ := follow_end hQ h h' eW f f' hm
    exact ⟨φ, h2, h3.le, fun _ => h3⟩

end IGBlueprint.Lib.N11_1FinFin
