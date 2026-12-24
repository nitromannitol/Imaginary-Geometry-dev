import IGBlueprint.Lib.N78_MymGat

/-!
# Node 78.1, `ChamberStep`: `FitStep`

`one`: a complete chamber fits to a lens, and it leaves at the exit of the lens. **`fitStep`**: `FitStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mym
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N77_5Second (Triple Span gap)
open IGBlueprint.Lib.N78_OlfFin (Clock)
open IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N78_Mxh
open IGBlueprint.Lib.N78_Mxt (lf)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {s : ℝ} {j : Bool} {m : ℕ} {x : DirectedPair} {I : AnnularCut} {B : DirectedPair} {D₀ D : Chamber}

theorem held_clock (hg : Gd p s j x) : ∃ χ, Clock (heldLift (pr x j)).pos (pr x j) χ := by
  obtain ⟨-, o, -, cl⟩ := N78_OlfFin.clock_of (N77_2Fin.cuts_of_ordered hg.ord).1 hg.ord.1
  exact ⟨_, cl⟩

/-- The past of the tip is in the stub. -/
theorem past_stub (hg : Gd p s true x) (hC : Cut p s true m x I B D₀) {τ : ℝ} (un : ∀ t, pt (Complex.exp ((lf x.2 x.1).pos t)) = I.stub.finish → t = τ) :
    ∀ t ≤ τ, pt (Complex.exp ((lf x.2 x.1).pos t)) ∈ I.stub.trace := by
  have hO := hg.ord
  obtain ⟨hgm, o', hη, cl⟩ := N78_OlfFin.clock_of (N77_2Fin.cuts_of_ordered hO).2 hO.2.1
  have e1 : I.stub.finish = pt (Complex.exp ((lf x.2 x.1).pos (o' s))) := by
    rw [hC.stub]; exact (N27_1.PrefixState.finish_prefixTo hgm.2.1 s).trans (congrArg pt (hη s))
  have e2 : o' s = τ := un _ e1.symm
  intro t ht
  rw [(N78_OlfFin.fill_ex (I := I) hgm hη hC.stub).2, e2]
  exact ⟨_, Or.inr ⟨t, ht, rfl⟩, rfl⟩

variable {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ : ℝ}

/-- **One chamber.** -/
theorem one (hg : Gd p s j x) (hC : Cut p s j m x I B D₀)
    (R : Rd I (pr B j) (pr B (!j)) (!j) (heldLift (pr x j)).pos (lf (pr x j) (pr x (!j))).pos Φ β θ dm y τ)
    (un : j = true → ∀ t, pt (Complex.exp ((lf (pr x j) (pr x (!j))).pos t)) = I.stub.finish → t = τ) (hD : D ∈ full I (pr B j) (!j)) :
    ∃ (n : ℕ) (c ue ul u₀ : ℝ), Fit s j m x I D n c ∧ Vis β D D₀ ue ul u₀ ∧ ul ∈ dm ∧ packed (Φ (β ul)) = (lensAt (pr x j) n).exit := by
  set A := pr x j with hA
  set P := heldLift A with hP
  set Q := lf A (pr x (!j)) with hQ
  have T : Triple P Q (P.translate 1) := (N77_5Second.triple_of hg.ord).1
  have hab := (N77_5Second.triple_of hg.ord).2.1
  have hB := hg.moves
  obtain ⟨χ₀, hcl⟩ := held_clock hg
  have fin : (!j) = false → I.stub.finish = pt (Complex.exp (Q.pos τ)) := fun h => (R.tip h).2.2.2
  have hjt : (!j) = false → j = true := fun h => by cases j; exacts [absurd h (by decide), rfl]
  have hst : (!j) = false → ∀ t ≤ τ, pt (Complex.exp (Q.pos t)) ∈ I.stub.trace := fun h => by
    obtain rfl := hjt h
    exact past_stub hg hC (un rfl)
  have hoff : (!j) = false → Q.pos τ ∉ range P.pos ∪ range (P.translate 1).pos := fun h hq => by
    obtain rfl := hjt h
    have h1 : ∃ r, Complex.exp (P.pos r) = Complex.exp (Q.pos τ) := by
      rcases hq with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r, by rw [hr]⟩
      · have hr : deck 1 (P.pos r) = Q.pos τ := hr
        exact ⟨r, by rw [← hr, exp_turn]⟩
    obtain ⟨r, hr⟩ := h1
    refine hg.off ?_
    rw [← hC.stub, fin h, ← hr, ← hcl.run r]
    exact ⟨_, Ioo_subset_Icc_self (hcl.mem r), rfl⟩
  -- the lens
  obtain ⟨v, hv⟩ : (cel D).Nonempty := by
    obtain ⟨z, hz, e⟩ := hD.1.1
    have h1 : z ∈ D.U := by rw [e]; exact mem_connectedComponentIn hz
    rw [cel_eq hD.1] at h1
    obtain ⟨v, hv, -⟩ := h1
    exact ⟨v, hv⟩
  obtain ⟨n, hn, en⟩ := exists_idx hg.whole hB (in_gap R hD.1 hv)
  set l := lensAt A n with hl
  have hinc := (lensAt_spec hn).1.1
  have hsub : Φ '' cel D ⊆ points l.dom := by
    rw [en]
    refine ((cel_pre hD.1).image _ (R.diff.mono (cel_strip hD.1)).continuousOn).subset_connectedComponentIn ⟨v, hv, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact in_gap R hD.1 hw
  obtain ⟨s', t', S⟩ := hB.span hn
  have H : Hol P Q Φ D l s' t' := ⟨T, hab, hinc, hB.cross l (lensAt_spec hn).1, S, hsub⟩
  obtain ⟨ue, ul, u₀, V⟩ := exists_vis R hD hC.last hC.edge
  obtain ⟨dl, hex, ⟨rl, hrl, erl, hrt⟩, hen⟩ := ends R hD V H hoff
  have hL := N77_1Fin.Lin.lift_ok R.core hinc
  have tip : ∀ {k : ℕ}, k ∈ lensIdx A → (!j) = false → (TipIn A k (orderedPrefix x.1 s) ↔ Q.pos τ ∈ points (lensAt A k).dom) := fun {k} hk h => by
    unfold TipIn
    rw [← hC.stub, fin h]
    exact ⟨tip_gap R.core (lensAt_spec hk).1.1, fun h => ⟨_, ⟨_, h, rfl⟩, rfl⟩⟩
  -- the seat
  have seat : ∃ (U : Set Sph) (e₀ : Sph), Seat l (sig A j (orderedPrefix x.1 s) n (pr x (!j))) U (past (!j) Q τ) e₀ ∧
      (∃ v ∈ cel D, ∃ z ∈ QuantumZipper.H, pt z ∈ U ∧ l.liftMap z = Φ v) ∧
      ((ue ∈ dm ∧ packed (Φ (β ue)) = e₀) ∨ (I.logPoint (β ue) = pt 0 ∧ e₀ = pt (-1))) ∧
      (j = true → (TipIn A n (orderedPrefix x.1 s) ↔ D.enter = I.start false)) ∧
      ((!j) = false → ¬ TipIn A n (orderedPrefix x.1 s) → ∀ r ∈ Ioo (0:ℝ) 1, lt r = τ → r ≤ s') := by
    have plain : (∀ r ∈ Ioo (0:ℝ) 1, (!j) = false → lt r = τ → r ≤ s') → ((ue ∈ dm ∧ packed (Φ (β ue)) = l.entry) ∨ (I.logPoint (β ue) = pt 0 ∧ l.entry = pt (-1))) →
        ((!j) = false → D.enter ≠ I.start false) → ∃ (U : Set Sph) (e₀ : Sph), Seat l (sig A j (orderedPrefix x.1 s) n (pr x (!j))) U (past (!j) Q τ) e₀ ∧
      (∃ v ∈ cel D, ∃ z ∈ QuantumZipper.H, pt z ∈ U ∧ l.liftMap z = Φ v) ∧
      ((ue ∈ dm ∧ packed (Φ (β ue)) = e₀) ∨ (I.logPoint (β ue) = pt 0 ∧ e₀ = pt (-1))) ∧
      (j = true → (TipIn A n (orderedPrefix x.1 s) ↔ D.enter = I.start false)) ∧
      ((!j) = false → ¬ TipIn A n (orderedPrefix x.1 s) → ∀ r ∈ Ioo (0:ℝ) 1, lt r = τ → r ≤ s') := fun h1 h2 h3 => by
      have hd : Disjoint (points l.dom) (past (!j) Q τ) := by
        refine disjoint_left.2 ?_
        rintro q hq ⟨h, t, ht, rfl⟩
        obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt t
        obtain ⟨r', hr', er'⟩ := N29_5Fin.exists_lt τ
        have k1 : r ≤ r' := (N29_5Fin.lt_strictMono.le_iff_le hr hr').1 (by rw [er']; exact ht)
        have k2 := N77_5Second.mem_span T.hb S H.crs (Ioo_subset_Icc_self hr) (by rw [N77_5Second.arc_mid hr]; exact subset_closure (mem_image_of_mem _ hq))
        have k3 : r = s' := le_antisymm (k1.trans (h1 r' hr' h er')) k2.1
        refine room_ends hinc.1 hq ?_
        rw [S.entry, ← k3, N77_5Second.arc_mid hr]
      have nt : (!j) = false → ¬ TipIn A n (orderedPrefix x.1 s) := fun h h4 =>
        disjoint_left.1 hd ((tip hn h).1 h4) ⟨h, τ, le_rfl, rfl⟩
      have es : sig A j (orderedPrefix x.1 s) n (pr x (!j)) = id := by
        unfold sig
        rw [ite_eq_right]
        rintro ⟨h4, h5⟩
        exact nt (by rw [h4]; rfl) h5
      obtain ⟨z, hz, ez⟩ := hL.surj (hsub ⟨v, hv, rfl⟩)
      rw [es]
      refine ⟨half, l.entry, id_seat hinc.1 hL hd, ⟨v, hv, z, hz, ⟨z, hz, rfl⟩, ez⟩, h2, fun h => ?_, fun h _ r hr er => h1 r hr h er⟩
      have h' : (!j) = false := by rw [h]; rfl
      exact iff_of_false (nt h') (h3 h')
    rcases hen with ⟨de, h1, h2⟩ | ⟨h, h0, de, hy, he, hd⟩ | ⟨h, h0, h1, h2⟩
    · exact plain (fun r hr h er => (h2 h).2 r hr er) (Or.inl ⟨de, h1⟩) fun h => (h2 h).1
    · obtain rfl := hjt h
      have hT : TipIn A n (orderedPrefix x.1 s) := (tip hn h).2 hd
      obtain ⟨y₁, s₁, t₁, χ, a, t, S₁, C, hy1, hy0, ey, yd, eh, -, -, ha, -, -, ea, ht, ec, eseg⟩ := hed hg hn hT
      have S₁ : Span l Q s₁ t₁ := S₁
      have ey1 : lt y₁ = τ := un rfl _ (by
        rw [hC.stub, ey]; exact (N77_5FinFst.Len.ex_mid hy0).symm)
      have C : N77_5FinFst.Len.ChT a.path l Q s₁ t₁ χ := by rw [ea]; exact C
      obtain ⟨U, SU, hU⟩ := tip_seat hinc.1 T.hb S₁ H.crs C ha ht (Ioo_subset_Icc_self hy1) hy0 ec
      have es : sig A true (orderedPrefix x.1 s) n (pr x (!true)) = StrongMarkov.segChart (a.segment t) := by
        unfold sig
        rw [ite_eq_left ⟨rfl, hT⟩]
        exact congrArg _ eseg
      rw [ey1] at SU
      rw [es]
      refine ⟨U, packed (Q.pos τ), SU, ?_, Or.inl ⟨de, by rw [(R.move ue de).2, hy]⟩, fun _ => iff_of_true hT he, fun _ h4 => absurd hT h4⟩
      obtain ⟨u, hu, hu1, -⟩ := seen R T hD V le_rfl V.lt le_rfl
      have hu' : u ∈ Icc ue ul := Ioo_subset_Icc_self hu
      have hl1 : ul < 1 := V.le.trans_lt V.one
      have du : u ∈ dm := R.most u ⟨V.zero.trans_lt hu.1, hu.2.trans hl1⟩
      obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y u)
      have H₁ : Hol P Q Φ D l s₁ t₁ := ⟨T, hab, hinc, H.crs, S₁, hsub⟩
      have k1 := (in_span R hD V H₁ ⟨V.lt.le, le_rfl⟩ dl hrl erl).1.2
      have k2 : r < rl := (N29_5Fin.lt_strictMono.lt_iff_lt hr hrl).1 (by rw [er, erl]; exact R.ymono du dl hu.2)
      have k3 : y₁ < r := (N29_5Fin.lt_strictMono.lt_iff_lt hy0 hr).1 (by rw [er, ey1, ← hy]; exact R.ymono de du hu.1)
      obtain ⟨z, hz, hzU, ez⟩ := hU r ⟨k3, k2.trans_le k1⟩ (by rw [er, ← (R.move u du).2]; exact hsub ⟨_, hu1, rfl⟩)
      exact ⟨β u, hu1, z, hz, hzU, by rw [ez, er, (R.move u du).2]⟩
    · exact plain (fun r hr h' => absurd (h'.symm.trans h) (by decide)) (Or.inr ⟨h1, h2⟩) fun h' => absurd (h'.symm.trans h) (by decide)
  obtain ⟨U, e₀, SU, hm, he, htip, hlate⟩ := seat
  obtain ⟨c, hc, hr⟩ := fit_read R hD V H hL SU (fill R hD H hL hst SU hm) dl hex he
  -- the place of the lens
  have hl0 : 0 < ul := V.zero.trans_lt V.lt
  have d0 : u₀ ∈ dm := R.most u₀ ⟨hl0.trans_le V.le, V.one⟩
  have hinm := (lensAt_spec hC.lens).1.1
  obtain ⟨sm, tm, Sm⟩ := hB.span hC.lens
  have gm : (lensAt A m).entry = packed (Q.pos (y u₀)) := by
    obtain ⟨hF, e1⟩ := R.move u₀ d0
    have hgate : pt (Complex.exp (Q.pos (y u₀))) = expPacked (lensAt A m).entry := by
      rw [← e1, R.exp _ hF, N78_FlfFin.pt_value hF.2.2]
      have h1 := hC.gate
      rw [← V.last] at h1; exact h1
    obtain ⟨c1, c2⟩ := R.con _ hF (R.edge u₀ (R.sub d0)) (by rw [V.last]; exact hC.last.2.2.2.1) (beta_mem R (Ico_subset_Icc_self (R.sub d0))) (fun h e => by
      obtain ⟨-, -, z2, -⟩ := R.tip h
      have := beta_inj R (Ico_subset_Icc_self (R.sub d0)) ⟨le_rfl, zero_le_one⟩ (OnePoint.coe_injective (e.trans (by rw [z2]; rfl)))
      exact (hl0.trans_le V.le).ne' this)
    rw [e1] at c1 c2
    exact gate_point T hcl hinm (hg.doub m hC.lens) c1 c2 hgate
  have hts : t' ≤ sm := by
    obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y u₀)
    rw [Sm.entry, ← er, ← N77_5Second.arc_mid hr] at gm
    rw [N77_5Second.arc_inj T.hb Sm.s0 (Ioo_subset_Icc_self hr) gm, ← hrt]
    refine (N29_5Fin.lt_strictMono.le_iff_le hrl hr).1 ?_
    rw [er, erl]; exact R.ymono.monotoneOn dl d0 V.le
  have hmid : n ∈ Mid A m j (orderedPrefix x.1 s) := by
    refine ⟨hn, ?_, fun h => ?_⟩
    · have hne : n ≠ m := by
        rintro rfl
        have := N77_5Second.arc_inj T.hb Sm.s0 S.s0 (Sm.entry.symm.trans S.entry)
        linarith [S.lt]
      rcases later_or hB hn hC.lens hne with h | h
      · exact h.2
      · linarith [hB.later hC.lens h Sm S, S.lt, Sm.lt]
    · have h' : (!j) = false := by rw [h]; rfl
      by_cases hT : TipIn A n (orderedPrefix x.1 s)
      · exact Or.inl hT
      right
      have hgap : Q.pos τ ∈ gap P (P.translate 1) := N77_5Second.mem_gap T (hoff h')
      obtain ⟨m₀, hm₀, e₀⟩ := exists_idx hg.whole hB hgap
      have hq : Q.pos τ ∈ points (lensAt A m₀).dom := by rw [e₀]; exact mem_connectedComponentIn hgap
      have hT₀ := (tip hm₀ h').2 hq
      refine ⟨m₀, hm₀, hT₀, (later_or hB hm₀ hn fun e => hT (e ▸ hT₀)).resolve_right fun h1 => ?_⟩
      obtain ⟨s₂, t₂, S₂⟩ := hB.span hm₀
      obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt τ
      have k1 := (N77_5Second.mem_span T.hb S₂ (hB.cross _ (lensAt_spec hm₀).1) (Ioo_subset_Icc_self hr) (by
        rw [N77_5Second.arc_mid hr, er]; exact subset_closure (mem_image_of_mem _ hq))).1
      linarith [hlate h' hT r hr er, hB.later hn h1 S S₂, S.lt]
  exact ⟨n, c, ue, ul, u₀, ⟨hmid, hc, htip, hr⟩, V, dl, hex⟩

/-- **`FitStep`**. -/
theorem fitStep : FitStep := by
  intro p s j m x I B D₀ hp hg hC
  obtain ⟨Λ, hΛ⟩ := N78_Mwc.exists_lg hC.marked
  obtain ⟨N, β, θ, r₁, r₂, y, τ, -, R, un⟩ := exists_rd hg hC hΛ
  have T := (N77_5Second.triple_of hg.ord).1
  choose n c ue ul u₀ hF V dl hex using fun D : full I (pr B j) (!j) => one hg hC R un D.2
  refine ⟨n, fun D D' e => ?_, fun D => ⟨c D, hF D⟩⟩
  have h1 : ul D = ul D' := by
    have h2 := (hex D).trans ((by rw [e] : (lensAt (pr x j) (n D)).exit = (lensAt (pr x j) (n D')).exit).trans (hex D').symm)
    have h3 := congrArg unpack h2
    rw [N29_5.unpack_packed, N29_5.unpack_packed, (R.move _ (dl D)).2, (R.move _ (dl D')).2] at h3
    exact R.ymono.injOn (dl D) (dl D') (R.core.lg.inj h3)
  obtain ⟨u, hu, hu1, hg1⟩ := seen R T D.2 (V D) (le_max_left (ue D) (ue D')) (max_lt (V D).lt (h1 ▸ (V D').lt)) le_rfl
  have hu0 : 0 < u := ((V D).zero.trans (le_max_left _ _)).trans_lt hu.1
  have du : u ∈ N78_Mwc.dom r₁ r₂ := R.most u ⟨hu0, hu.2.trans ((V D).le.trans_lt (V D).one)⟩
  obtain ⟨f1, f2⟩ := free R du (fun _ => hu0) hg1
  have hu2 := cel_mem D'.2.1 ((cel_closure D'.2.1).1 ((V D').stay u ⟨(le_max_right _ _).trans hu.1.le, h1 ▸ hu.2.le⟩)) f1 f2
  refine Subtype.ext (N78_Mhg.same_marks R.marked R.ord D.2 D'.2 ?_)
  obtain ⟨z, -, ez⟩ := D.2.1.1
  obtain ⟨z', -, ez'⟩ := D'.2.1.1
  have k1 : pt (β u) ∈ D.1.U := hu1
  have k2 : pt (β u) ∈ D'.1.U := hu2
  rw [ez] at k1 ⊢
  rw [ez'] at k2 ⊢
  exact (connectedComponentIn_eq k1).trans (connectedComponentIn_eq k2).symm

end IGBlueprint.Lib.N78_Mym
