import IGBlueprint.Lib.N69_1FinRchSit

/-!
# Node 69.1 for any alphabet: the paths of all programs at one field

As `N69_1FinRea`, for the programs of an alphabet; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run disk_ne contact_on)
open IGBlueprint.Lib.N69_1Fin (Spl om Fr om_free pendF pendF_no pendF_hit pendF_add pendF_congr pendF_suffix hitsF least tr_map Gaps gaps_disk ord_bk ord_once ord_gap before_iff ord_disj back back_ft flip_mem gLo gHi back_image free_contact contact_free sep_gap gam late_half arc_whole arcF arcF_map arcF_trace arcF_ends arcF_simple arcF_congr arc_through arc_between arc_clock pend_arc)

local notation "I" => unitInterval

theorem dict_pool {A : Set ℝ} {D : HitBook} {p : HitProgram} (h : p ∈ dicA A D) : p ∈ (Pool A) := ⟨h.1, h.2.1⟩

namespace Site

variable {A : Set ℝ} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {Q : HField → Prop} {g : HField} {d : Chamber → RoundCell} (H : Site A D K w u Q g d)
  {C : Chamber} {p : HitProgram} {x : Sph} {a : Chamber → HitProgram}
include H

/-- The assignment `a` solves the equation for `p`. -/
structure Sol (p : HitProgram) (a : Chamber → HitProgram) : Prop where
  pool : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)
  eqn : ∀ C ∈ Gaps (geometricBanks K w u g), a C = ⟨pendF D (coverDisk u ∘ H.pth a) (gLo (fullLift K w u g) C) 0 p.tests,p.last⟩

theorem exists_sol (hp : p ∈ (Pool A)) : ∃ a, H.Sol p a := by
  obtain ⟨a, h1, h2⟩ := spl_solve H.spl (D := D) (Φ := coverDisk u) (fun a ha => H.cov_cont ha) p.last p.tests.length p.tests le_rfl hp 0
    ⟨le_rfl, zero_le_one⟩ H.free0
  exact ⟨a, h1, fun C hC => h2 C hC (H.spl.lo C hC)⟩

omit H in
theorem x_ne (hx : x ∈ half) : x ≠ pt 0 := N57_2Fin.half_ne hx

/-- The time of a common interior contact. -/
theorem time_pos (hx : x ∈ commonInterior (geometricBanks K w u g)) : 0 < 1 - ft (fullLift K w u g) x := by
  refine sub_pos.2 ((ft_mem _ _).2.lt_of_ne fun e => x_ne hx.1.2 ?_)
  rw [← first_run ((ord_bk H.ord).sub hx.1.1.1), show (fullLift K w u g).firstTime {x} = 1 from e]; exact H.finish0

theorem pth_cont (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) : Continuous (H.pth a) := H.spl.om_cont ha

theorem pth_inj (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) (hx : x ∈ commonInterior (geometricBanks K w u g)) :
    InjOn (H.pth a) (Icc 0 (1 - ft (fullLift K w u g) x)) := H.inj ha hx

theorem through_x (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) (hx : x ∈ commonInterior (geometricBanks K w u g)) :
    (Curve.ofFun (H.pth a)).through {x} = arcF (H.pth a) 0 (1 - ft (fullLift K w u g) x) := by
  have hp := H.pth_contact (a := a) hx.1.1
  have hT := H.time_pos hx
  have h := arc_through (G := H.pth a) (p := 1 - ft (fullLift K w u g) x) zero_lt_one (H.pth_cont ha).continuousOn
    ⟨hT.le, sub_le_self _ (ft_mem _ _).1⟩ fun t ht e => ht.2.ne (H.pth_inj ha hx ⟨ht.1, ht.2.le⟩ ⟨hT.le, le_rfl⟩ e)
  rwa [hp, ← arc_whole] at h

/-- The times of a gap before `x`. -/
theorem gap_le (hx : x ∈ (geometricBanks K w u g).contacts) (hC : Before (geometricBanks K w u g) C x) :
    gLo (fullLift K w u g) C < gHi (fullLift K w u g) C ∧ gHi (fullLift K w u g) C ≤ 1 - ft (fullLift K w u g) x :=
  ⟨sub_lt_sub_left ((ord_bk H.ord).lt hC.1) _, sub_le_sub_left ((before_iff H.ord hx).1 hC).2 _⟩

/-- In a gap the path is the path of the program of the gap. -/
theorem pth_gap (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) (hC : C ∈ Gaps (geometricBanks K w u g)) :
    arcF (H.pth a) (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C) =
      (wayG D K (coverDisk u ∘ (d C).f) (a C) ((d C).coverField K u g)).map (d C).f := by
  rw [← N60_4Fin.part_all ((wayG D K (coverDisk u ∘ (d C).f) (a C) ((d C).coverField K u g)).map (d C).f)]
  refine N5_2.ofFun_congr fun s hs => ?_
  have hlt := H.spl.lt C hC
  have h := H.spl.om_cl ha hC (N47_2Fin.aff_mem hlt.le hs)
  refine h.trans ?_
  have hd : gHi (fullLift K w u g) C - gLo (fullLift K w u g) C ≠ 0 := by linarith
  show gam D K u g d C (a C) _ = gam D K u g d C (a C) (0 + (1 - 0) * s)
  congr 1
  field_simp; ring

/-- **The path of a solution before a common interior contact.** -/
theorem reads (hx : x ∈ commonInterior (geometricBanks K w u g)) (hs : H.Sol p a) :
    let B := (Curve.ofFun (H.pth a)).through {x}
    (x ∈ (Curve.ofFun (H.pth a)).trace ∧ B.start = pt 0 ∧ B.finish = x ∧ B.Simple ∧ B.openTrace ⊆ half ∧ ContinuousOn (coverDisk u) B.trace) ∧
    ∀ C, Before (geometricBanks K w u g) C x →
      let q := pending p D u (B.through {C.leave})
      let c := Outward.initial (dual K) (d C).b (centeredOut (dual K) ((d C).coverField K u g))
      let v := q.result D (coverDisk u ∘ (d C).f) (dual K) c
      B.precedes C.leave C.enter ∧ v.state.done = true ∧ B.between C.leave C.enter = v.state.past.map (d C).f := by
  have hT := H.time_pos hx
  set T := 1 - ft (fullLift K w u g) x with eT
  have hT1 : T ≤ 1 := sub_le_self _ (ft_mem _ _).1
  have hp := H.pth_contact (a := a) hx.1.1
  have hc := H.pth_cont hs.pool
  have hi := H.pth_inj hs.pool hx
  have hx' := H.through_x hs.pool hx
  have hsim : (arcF (H.pth a) 0 T).Simple := arcF_simple hT hc.continuousOn hi
  have htr := arcF_trace (G := H.pth a) hT.le hc.continuousOn
  have hen := arcF_ends (G := H.pth a) hT.le hc.continuousOn
  intro B
  have hB : B = arcF (H.pth a) 0 T := hx'
  rw [hB]
  refine ⟨⟨?_, hen.1.trans H.pth_zero, hen.2.trans hp, hsim, ?_, ?_⟩, fun C hC => ?_⟩
  · rw [arc_whole, arcF_trace zero_le_one hc.continuousOn]
    exact ⟨T, ⟨hT.le, hT1⟩, hp⟩
  · rintro _ ⟨v, hv, rfl⟩
    have h1 : (arcF (H.pth a) 0 T).run v ∈ (arcF (H.pth a) 0 T).trace := ⟨v, ⟨hv.1.le, hv.2.le⟩, rfl⟩
    have h2 : (arcF (H.pth a) 0 T).run v ≠ pt 0 := fun e =>
      hv.1.ne' (hsim ⟨hv.1.le, hv.2.le⟩ ⟨le_rfl, zero_le_one⟩ (e.trans (hen.1.trans H.pth_zero).symm))
    rw [htr] at h1
    obtain ⟨t, ht, e⟩ := h1
    obtain ⟨r, hr, e'⟩ := H.on_lift hs.pool H.free0 (free_contact H.ord hx.1.1) ht
    have e'' : (fullLift K w u g).run r = (arcF (H.pth a) 0 T).run v := e'.trans e
    rw [← e''] at h2 ⊢
    rw [sub_sub_cancel, sub_zero] at hr
    exact late_half H.encl H.lift_closed hx ⟨(ft_mem _ _).1.trans hr.1, hr.2⟩ hr.1 (by rw [H.finish0]; exact h2)
  · refine H.shape.2.2.2.2.2.1.mono ?_
    rw [htr]
    rintro _ ⟨t, ht, rfl⟩
    exact H.lift_closed (H.in_closed hs.pool ⟨ht.1, ht.2.trans hT1⟩)
  · have hCG : C ∈ Gaps (geometricBanks K w u g) := ⟨x, hx, hC⟩
    obtain ⟨l1, l2⟩ := H.gap_le hx.1.1 hC
    have l0 := H.spl.lo C hCG
    have e1 : H.pth a (gLo (fullLift K w u g) C) = C.leave := H.pth_contact hC.1.2.1
    have e2 : H.pth a (gHi (fullLift K w u g) C) = C.enter := H.pth_contact hC.1.1
    have b := arc_between (G := H.pth a) hT hc.continuousOn hi l0 l1.le l2
    rw [e1, e2] at b
    have t1 := arc_through (G := H.pth a) (p := gLo (fullLift K w u g) C) hT hc.continuousOn ⟨l0, l1.le.trans l2⟩
      fun t ht e => ht.2.ne (hi ⟨ht.1, ht.2.le.trans (l1.le.trans l2)⟩ ⟨l0, l1.le.trans l2⟩ e)
    rw [e1] at t1
    have hcc : ContinuousOn (coverDisk u ∘ H.pth a) (Icc 0 (gLo (fullLift K w u g) C)) :=
      (H.cov_cont hs.pool).mono (Icc_subset_Icc_right (l1.le.trans (l2.trans hT1)))
    have hq : pending p D u ((arcF (H.pth a) 0 T).through {C.leave}) = a C := by
      rw [t1, hs.eqn C hCG]
      unfold pending
      rw [arcF_map l0 hc.continuousOn hcc, pend_arc p.tests l0 hcc]
    intro q c v
    have hv : v = runG D K (coverDisk u ∘ (d C).f) (a C) ((d C).coverField K u g) := by
      show HitProgram.result (pending p D u _) _ _ _ (Outward.initial _ (d C).b _) = _
      rw [hq, (H.cell C hCG).data]; rfl
    refine ⟨b.1, ?_, ?_⟩
    · rw [hv]; exact (H.cell C hCG).good.done _ (hs.pool C hCG)
    · rw [b.2, hv]; exact H.pth_gap hs.pool hCG

/-- **The path of a program starts like the path of its first angle.** -/
theorem initial (hx : x ∈ commonInterior (geometricBanks K w u g)) (hp : p ∈ dicA A D) (hs : H.Sol p a)
    (hth : ∀ θ ∈ A, ∃ x ∈ commonInterior (geometricBanks K w u g), ∃ B, Threads A D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (rayD K w u θ g).part 0 t) :
    (((Curve.ofFun (H.pth a)).through {x}).map (coverDisk u)).initialAgreement (origin p K w u g) := by
  have hθ : p.first ∈ A := by
    refine hp.1.2 _ ?_
    unfold HitProgram.first
    obtain ⟨θ, l, h⟩ := List.exists_cons_of_ne_nil hp.1.1
    rw [h]; exact List.mem_cons_self
  set θ := p.first with eθ
  have hor : origin p K w u g = rayD K w u θ g := rfl
  obtain ⟨x₀, hx₀, B₀, hB, t₀, ht₀, e₀⟩ := hth θ hθ
  set ah : Chamber → HitProgram := fun _ => held θ
  have hh : held θ ∈ (Pool A) := ⟨⟨by simp [held, HitProgram.letters], fun θ' h' => by
    simp only [held, HitProgram.letters, List.map_nil, Option.toList_some, List.nil_append, List.mem_singleton] at h'; exact h' ▸ hθ⟩, rfl⟩
  have hhP : ∀ C ∈ Gaps (geometricBanks K w u g), ah C ∈ (Pool A) := fun _ _ => hh
  have hT := H.time_pos hx
  have hT0 := H.time_pos hx₀
  set T := 1 - ft (fullLift K w u g) x
  set T₀ := 1 - ft (fullLift K w u g) x₀ with eT0
  have hT1 : T ≤ 1 := sub_le_self _ (ft_mem _ _).1
  have hT01 : T₀ ≤ 1 := sub_le_self _ (ft_mem _ _).1
  have hc := H.pth_cont hs.pool
  have hch := H.pth_cont hhP
  have hb := ord_bk H.ord
  -- the threaded curve
  have e1 : B₀ = arcF (H.pth ah) 0 T₀ := by
    refine N44_1Fin.BacAux.simple_same hB.simple (arcF_simple hT0 hch.continuousOn (H.pth_inj hhP hx₀)) ?_
      (hB.start.trans ((arcF_ends hT0.le hch.continuousOn).1.trans H.pth_zero).symm)
    rw [hB.trace d fun C hC => H.cell C ⟨x₀, hx₀, hC⟩, arcF_trace hT0.le hch.continuousOn]
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro z ⟨hz, hzx⟩
      exact ⟨1 - ft (fullLift K w u g) z, ⟨sub_nonneg.2 (ft_mem _ _).2, sub_le_sub_left ((hb.prec hz.1 hx₀.1.1.1).1 hzx) _⟩, H.pth_contact hz⟩
    · refine iUnion₂_subset fun C hC => ?_
      have hC : Before (geometricBanks K w u g) C x₀ := hC
      have hCG : C ∈ Gaps (geometricBanks K w u g) := ⟨x₀, hx₀, hC⟩
      obtain ⟨l1, l2⟩ := H.gap_le hx₀.1.1 hC
      have h1 := H.pth_gap hhP hCG
      rw [show ((wayG D K (coverDisk u ∘ (d C).f) (held θ) ((d C).coverField K u g)).map (d C).f) = _ from h1.symm, arcF_trace l1.le hch.continuousOn]
      exact image_mono (Icc_subset_Icc (H.spl.lo C hCG) l2)
    · rintro _ ⟨t, ht, rfl⟩
      by_cases hf : t ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g))
      · have h1 := contact_free H.ord hx₀ ht hf
        have h2 : H.pth ah t = back (fullLift K w u g) t := om_free hf
        rw [h2]
        have h3 := ord_once H.ord h1 (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ rfl
        exact Or.inl ⟨h1, (hb.prec h1.1 hx₀.1.1.1).2 (by rw [← h3]; linarith [ht.2])⟩
      · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
        obtain ⟨C, hC, h1⟩ := hf
        have h2 : Before (geometricBanks K w u g) C x₀ := (before_iff H.ord hx₀.1.1).2 ⟨gaps_disk hC, not_lt.1 fun h3 =>
          absurd (hb.free (gaps_disk hC) hx₀.1.1 h3) (not_le.2 (by have := h1.1; unfold gLo at this; linarith [ht.2]))⟩
        refine Or.inr (mem_iUnion₂.2 ⟨C, h2, ?_⟩)
        have h4 := H.pth_gap hhP hC
        rw [show ((wayG D K (coverDisk u ∘ (d C).f) (held θ) ((d C).coverField K u g)).map (d C).f) = _ from h4.symm,
          arcF_trace (H.spl.lt C hC).le hch.continuousOn]
        exact ⟨t, ⟨h1.1.le, h1.2.le⟩, rfl⟩
  -- an early contact before the first test
  have hcz : (coverDisk u ∘ H.pth a) 0 = pt 0 := by
    show coverDisk u (H.pth a 0) = _
    rw [H.pth_zero]; exact N57_2Fin.cov_zero u
  obtain ⟨δ, hδ, hno⟩ : ∃ δ > 0, ∀ i l, p.tests = i::l → ∀ t ∈ Icc 0 δ, t ≤ 1 → coverDisk u (H.pth a t) ∉ pt '' D.tests i.2 := by
    match hpt : p.tests with
    | [] => exact ⟨1, zero_lt_one, fun i l h => by cases h⟩
    | i::l =>
      have h1 : pt 0 ∉ pt '' D.tests i.2 := hp.2.2 i l hpt
      have h2 := (H.cov_cont hs.pool) 0 ⟨le_rfl, zero_le_one⟩ ((N47_4Fin.isClosed_test D i.2).isOpen_compl.mem_nhds (by rw [hcz]; exact h1))
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (mem_map.1 h2)
      refine ⟨δ / 2, by positivity, fun i' l' h t ht ht1 => ?_⟩
      cases h
      exact h3 ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2], ht.1, ht1⟩
  obtain ⟨z, hz, hy0, hyδ⟩ := H.small (δ := min δ (min T T₀)) (lt_min hδ (lt_min hT hT0))
  set y := 1 - ft (fullLift K w u g) z with ey
  have y1 : y ≤ δ := hyδ.le.trans (min_le_left _ _)
  have y2 : y ≤ T := hyδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have y3 : y ≤ T₀ := hyδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hyf := free_contact H.ord hz
  have hsame : ∀ t ≤ y, H.pth a t = H.pth ah t := fun t ht => H.spl.om_eq (fun C hC hCy v _ => by
    have hCh : gHi (fullLift K w u g) C ≤ y := not_lt.1 fun h => hyf C hC ⟨hCy, h⟩
    have l0 := H.spl.lo C hC
    have l1 := H.spl.lt C hC
    have h1 : a C = p := by
      rw [hs.eqn C hC]
      match hpt : p.tests with
      | [] => 
        show (⟨[],p.last⟩ : HitProgram) = p
        rw [← hpt]
      | i::l =>
        rw [pendF_no (G := coverDisk u ∘ H.pth a) fun t ht => hno i l hpt t ⟨ht.1, ht.2.trans (hCy.le.trans y1)⟩ (ht.2.trans (hCy.le.trans (y2.trans hT1))), ← hpt]
    have h2 : wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g) = wayG D K (coverDisk u ∘ (d C).f) (held θ) ((d C).coverField K u g) := by
      match hpt : p.tests with
      | [] =>
        obtain ⟨θ', hθ'⟩ := Option.isSome_iff_exists.1 hp.2.1
        have h3 : p = held θ' := by
          have : p = ⟨p.tests,p.last⟩ := rfl
          rw [this, hpt, hθ']; rfl
        have h4 : θ = θ' := by rw [eθ, h3]; rfl
        rw [h4, ← h3]
      | (θ',i)::l =>
        have h4 : θ = θ' := by rw [eθ]; unfold HitProgram.first HitProgram.letters; rw [hpt]; rfl
        rw [h4]
        refine (H.cell C hC).good.same p (dict_pool hp) θ' i l hpt (Or.inr ?_)
        have hw := H.way_half hC (dict_pool hp)
        have hcw : ContinuousOn (coverDisk u ∘ (d C).f) (wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g)).trace := by
          refine H.shape.2.2.2.2.2.1.comp ((H.strip hC).1.1.2.mono hw) fun q hq => H.lift_closed ?_
          have h5 : (d C).f q ∈ (d C).f '' (chordG K ((d C).coverField K u g)).trace := mem_image_of_mem _ ((H.cell C hC).good.chord p (dict_pool hp) hq)
          rw [H.chord_piece hC] at h5
          obtain ⟨r, hr, e⟩ := h5
          exact ⟨r, ⟨(ft_mem _ _).1.trans hr.1, hr.2.trans (ft_mem _ _).2⟩, e⟩
        rw [tr_map hcw, disjoint_left]
        rintro _ ⟨q, hq, rfl⟩
        have h6 := H.pth_gap hs.pool hC
        rw [h1] at h6
        have h7 : (d C).f q ∈ (arcF (H.pth a) (gLo (fullLift K w u g) C) (gHi (fullLift K w u g) C)).trace := by
          rw [h6, tr_map ((H.strip hC).1.1.2.mono hw)]; exact mem_image_of_mem _ hq
        rw [arcF_trace l1.le hc.continuousOn] at h7
        obtain ⟨t, ht, e⟩ := h7
        show coverDisk u ((d C).f q) ∉ _
        rw [← e]
        exact hno _ l hpt t ⟨l0.trans ht.1, ht.2.trans (hCh.trans y1)⟩ (ht.2.trans (hCh.trans (y2.trans hT1)))
    show gam D K u g d C (a C) v = gam D K u g d C (held θ) v
    unfold gam
    rw [h1, h2]) ht
  -- the common start
  have hcc := H.cov_cont hs.pool
  have hcch := H.cov_cont hhP
  have hpre : ∀ {G : ℝ → Sph} {T : ℝ}, 0 < T → y ≤ T → ContinuousOn G (Icc 0 T) → (arcF G 0 y).Prefix (arcF G 0 T) := fun hT hyT hG => by
    obtain ⟨κ, h0, h1, h2, -⟩ := arc_clock hT hG
    have h3 := h2 0 y le_rfl hy0.le hyT
    have h4 := h2 y _ hy0.le hyT le_rfl
    exact ⟨κ y, ⟨h0 ▸ h3.1, h1 ▸ h4.1⟩, by have h5 := h3.2; rwa [h0] at h5⟩
  have c1 : ContinuousOn (coverDisk u ∘ H.pth a) (Icc 0 T) := hcc.mono (Icc_subset_Icc_right hT1)
  have c2 : ContinuousOn (coverDisk u ∘ H.pth ah) (Icc 0 T₀) := hcch.mono (Icc_subset_Icc_right hT01)
  refine ⟨arcF (coverDisk u ∘ H.pth a) 0 y, ?_, ?_, ?_⟩
  · unfold Curve.Nontrivial
    rw [arcF_trace hy0.le (c1.mono (Icc_subset_Icc_right y2))]
    refine ⟨_, ⟨0, ⟨le_rfl, hy0.le⟩, rfl⟩, _, ⟨y, ⟨hy0.le, le_rfl⟩, rfl⟩, ?_⟩
    rw [hcz]
    show pt 0 ≠ coverDisk u (H.pth a y)
    rw [H.pth_contact hz]
    refine (N57_2Fin.cov_ne u fun e => ?_).symm
    have h1 : ft (fullLift K w u g) z ∈ (fullLift K w u g).times (pt 0) := ⟨ft_mem _ _, by rw [← e]; exact first_run (hb.sub hz.1)⟩
    rw [H.shape.2.2.1] at h1
    have h2 : ft (fullLift K w u g) z = 1 := h1
    linarith
  · rw [H.through_x hs.pool hx, arcF_map hT.le hc.continuousOn c1]
    exact hpre hT y2 c1
  · rw [hor]
    refine StrongMarkov.prefix_trans ?_ ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, rfl⟩
    rw [← e₀, e1, arcF_map hT0.le hch.continuousOn c2,
      arcF_congr hy0.le (G := coverDisk u ∘ H.pth a) (G' := coverDisk u ∘ H.pth ah) fun t ht => congrArg (coverDisk u) (hsame t ht.2)]
    exact hpre hT0 y3 c2

end Site

end IGBlueprint.Lib.N69_1Rch
