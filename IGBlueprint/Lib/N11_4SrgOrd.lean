import IGBlueprint.Lib.N11_4SrgCom
import IGBlueprint.Lib.N11_4SqgA
import IGBlueprint.Lib.N11_4SqmPth

/-! # Node 11.4, the middle of a walk, the gate `1` at an end without a box: the order from the pieces of the two banks

`inv_cont`, `clk`: a curve which runs on the picture of a line has a continuous, strictly monotone clock on this line. `Slb`: the piece `a` of a curve `F`,
which runs from the first end `Φ.a`, over `[σ, τ]`: before it `F` lies in `N`, after it in `C`. `order_free`: the clause `Order` for the gate `1`, from the
pieces of the middle and of the flank, if the path is a first run along the flank (longer than the piece) and a rest `P₂` in `C`. The connected set of the clause
is the line without the interval between the two pieces, through the pole. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Sdj (dir dir_cont dir_inj dir_ends turn_zero oth Geo)
open IGBlueprint.Lib.N11_4Sqq (Sit)
open IGBlueprint.Lib.N11_4Sqn (real_cont)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N11_3Fin (I0 I1 seg_run)
open IGBlueprint.Lib.N12_2Fin (tip)
open Strand (Based)

local notation "I" => unitInterval

/-! ### Clocks -/

theorem inv_cont {α : Type} [TopologicalSpace α] {K : Set α} (hK : IsCompact K) {φ : α → Sph} (c : ContinuousOn φ K) (i : InjOn φ K) {S : Set ℝ} {g : ℝ → α}
    (m : ∀ s ∈ S, g s ∈ K) (h : ContinuousOn (fun s => φ (g s)) S) : ContinuousOn g S := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have emb : IsClosedEmbedding (Set.domRestrict K φ) := (continuousOn_iff_continuous_domRestrict.1 c).isClosedEmbedding (injOn_iff_injective.1 i)
  rw [continuousOn_iff_continuous_domRestrict]
  let g' : S → K := fun v => ⟨g v, m v v.2⟩
  have h1 : Continuous g' := by
    rw [emb.isInducing.continuous_iff]
    exact continuousOn_iff_continuous_domRestrict.1 h
  exact continuous_subtype_val.comp h1

theorem ri {a b : ℝ} (h : realPt a = realPt b) : a = b := Complex.ofReal_injective (OnePoint.coe_injective h)

/-- **The clock of a curve on a ray of the line**, from the end point `0` on. -/
theorem clk {φ : SphereMap} (cφ : ContinuousOn φ (closure half)) (iφ : InjOn φ (closure half)) {ε : ℝ} (hε : ε * ε = 1) {F : ℝ → Sph} (cF : ContinuousOn F I)
    (iF : InjOn F I) (h0 : F 0 = φ (pt 0)) (hF : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ φ (realPt (ε * r)) = F u) :
    ∃ k : ℝ → ℝ, ContinuousOn k (Ico 0 1) ∧ StrictMonoOn k (Ico 0 1) ∧ k 0 = 0 ∧ ∀ u ∈ Ico (0 : ℝ) 1, φ (realPt (ε * k u)) = F u := by
  have hr0 : realPt 0 = pt 0 := by simp [realPt]
  have ex : ∀ u ∈ Ico (0 : ℝ) 1, ∃ r : ℝ, (0 < u → 0 < r) ∧ (u = 0 → r = 0) ∧ φ (realPt (ε * r)) = F u := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · exact ⟨0, fun h => absurd h (lt_irrefl _), fun _ => rfl, by rw [mul_zero, hr0, h0]⟩
    · obtain ⟨r, h1, h2⟩ := hF u ⟨h, hu.2⟩
      exact ⟨r, fun _ => h1, fun e => absurd e h.ne', h2⟩
  choose! k k1 k2 k3 using ex
  have sI : Ico (0 : ℝ) 1 ⊆ I := Ico_subset_Icc_self
  have e2 : ∀ r : ℝ, ε * (ε * r) = r := fun r => by rw [← mul_assoc, hε, one_mul]
  have c1 : ContinuousOn (fun u => realPt (ε * k u)) (Ico 0 1) := inv_cont isClosed_closure.isCompact cφ iφ (fun _ _ => realPt_mem _)
    ((cF.mono sI).congr fun u hu => k3 u hu)
  have ck : ContinuousOn k (Ico 0 1) := by
    have h1 : ContinuousOn (fun u => ε * (value (realPt (ε * k u))).re) (Ico 0 1) := continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (N11_4Sqq.value_cont.comp c1 fun u _ => OnePoint.coe_ne_infty _))
    refine h1.congr fun u _ => ?_
    show k u = ε * (ε * k u)
    rw [e2]
  have ik : InjOn k (Ico 0 1) := fun u hu v hv e => iF (sI hu) (sI hv) (by rw [← k3 u hu, ← k3 v hv, e])
  have z0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  refine ⟨k, ck, fun u hu v hv h => ?_, k2 0 z0 rfl, k3⟩
  have hv0 : 0 < v := hu.1.trans_lt h
  have sv : Icc 0 v ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt hv.2⟩
  rcases (ck.mono sv).strictMonoOn_of_injOn_Icc' hv0.le (ik.mono sv) with m | m
  · exact m ⟨hu.1, h.le⟩ ⟨hv0.le, le_rfl⟩ h
  · have := m ⟨le_rfl, hv0.le⟩ ⟨hv0.le, le_rfl⟩ hv0
    rw [k2 0 z0 rfl] at this
    exact absurd (k1 v hv hv0) this.le.not_gt

/-! ### Pieces -/

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

/-- `a` is the piece of `F` over `[σ, τ]`, in the coordinates of the shields at the first end; it lies in the window of this end. -/
structure Slb (Φ : Strand A) (N C : Set Sph) (F : ℝ → Sph) (a : Curve) (σ τ : ℝ) : Prop where
  lo : 0 ≤ σ
  lt : σ < τ
  hi : τ < 1
  clock : ∃ κ : ℝ → ℝ, ContinuousOn κ I ∧ StrictMonoOn κ I ∧ κ 0 = σ ∧ κ 1 = τ ∧ ∀ s ∈ I, F (κ s) = up Φ Φ.a (a.run s)
  inN : ∀ u ∈ Icc 0 σ, F u ∈ up Φ Φ.a '' N
  inC : ∀ u ∈ Icc τ 1, F u ∈ up Φ Φ.a '' C
  win : ∀ u ∈ Icc 0 τ, F u ∈ wnd Φ Φ.a

/-- The curve `c` from the first end on. -/
def frm (Φ : Strand A) (c : Curve) : ℝ → Sph := dir true Φ.a c.run

theorem frm_cont (Φ : Strand A) (c : Curve) : ContinuousOn (frm Φ c) I := dir_cont (N11_3Fin.run_cont c)
theorem frm_inj (Φ : Strand A) {c : Curve} (h : c.Simple) : InjOn (frm Φ c) I := dir_inj h
theorem frm_zero (Φ : Strand A) {c : Curve} (h : halfChord c) : frm Φ c 0 = tip Φ.a := (dir_ends (i := true) (N11_3Fin.run_cont c) (seg_run c) h).1

theorem frm_open (Φ : Strand A) (c : Curve) {p : Sph} : p ∈ c.openTrace ↔ ∃ u ∈ Ioo (0 : ℝ) 1, frm Φ c u = p := by
  unfold frm dir
  split_ifs
  · exact Iff.rfl
  · constructor
    · rintro ⟨u, hu, e⟩; exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by rw [sub_sub_cancel]; exact e⟩
    · rintro ⟨u, hu, e⟩; exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, e⟩

theorem frm_trace (Φ : Strand A) (c : Curve) {p : Sph} : p ∈ c.trace ↔ ∃ u ∈ I, frm Φ c u = p := by
  unfold frm dir
  split_ifs
  · exact Iff.rfl
  · constructor
    · rintro ⟨u, hu, e⟩; exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by rw [sub_sub_cancel]; exact e⟩
    · rintro ⟨u, hu, e⟩; exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, e⟩

theorem frm_one (Φ : Strand A) {c : Curve} (h : halfChord c) : frm Φ c 1 = tip Φ.b := by
  unfold frm dir Strand.a Strand.b
  have h0 : c.run 0 = pt 0 := h.1
  have h1 : c.run 1 = pole := h.2.1
  cases Φ.i <;> simp [endA, endB, h0, h1, tip]

/-- **The situation of the lane**, for every state (also for an idle walk). -/
theorem sit_all (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) {φ : SphereMap} {V : Region}
    (L : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V) (hw : (way z.u z.m).trace ⊆ closure V) (hr : z.d.region ⊆ V) :
    Sit (N11_4Sdp.chartSide Φ.i Φ.s) φ V (wal Φ z.y) z.x.trace z.P.trace z.d.region := by
  have eg : φ pole = z.d.goal := by rw [L.goal, h.goal, N11_4Ssn.ends_turn]
  have hop : ∀ r : ℝ, (N11_4Sdp.chartSide Φ.i Φ.s).sign * r < 0 → φ (realPt r) ∈ z.x.openTrace := fun r hr => by
    rw [← L.bank_mid]
    refine mem_image_of_mem φ ⟨r, ?_, rfl⟩
    show 0 < (N11_4Sdp.chartSide Φ.i Φ.s).opp.sign * r
    generalize N11_4Sdp.chartSide Φ.i Φ.s = t at hr ⊢
    cases t <;> simp only [Side.sign, Side.opp] at hr ⊢ <;> linarith
  have hcl : closure V ⊆ φ '' closure half := by
    have h1 : V = φ '' half := L.chart.1.2.2.1.image_eq.symm
    refine closure_minimal (by rw [h1]; exact image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn L.chart.2).isClosed
  have st : z.P.start = (way z.u z.m).start := (N11_4Ssn.thr h.way.simple (N11_4Ssa.way_trace h (N11_4Ssa.launch_mem h)) (N11_4Ssa.launch_ne G h)).2.2.2
  exact
    { chart := L.chart
      inj := L.inj
      sub := L.sub
      comp := N11_4Sha.flk_wal (Φ := Φ) z.x z.y ▸ L.comp
      own := fun r hr => by
        rw [N11_4Sqq.wal_img L, N10_7Fin.rim_trace]
        refine mem_image_of_mem φ ?_
        rw [← N10_7Fin.rim_trace, N7_3Fin.alongRay_trace]; exact Or.inr ⟨r, hr, rfl⟩
      opp := fun r hr => N11_4Ssn.open_sub _ (hop r hr)
      closed := N9_8.isClosed_trace _
      conn := N12_2Fin.conn_trace _
      img := N11_4Scw.P_sub.trans (hw.trans hcl)
      miss := fun r hr hp => disjoint_left.1 h.way.off (N11_4Scw.P_sub hp) (hop r hr)
      far := by rw [eg, h.goal]; exact fun k => N11_4Ssa.aim G B h (N11_4Scw.P_sub k)
      zero := by rw [L.launch, ← h.way.start, ← st]; exact ⟨0, I0, rfl⟩
      region := N11_4Sqq.flanks_eq (Φ := Φ) z ▸ h.region
      rsub := hr
      goal := by
        rw [eg]
        exact ((h.good.2.1.2 _ N17_2Chart.pole_mem).mono subset_closure).mem_closure N17_2Chart.pole_mem h.good.2.1.1.2.2.1.mapsTo }

theorem opp_sign (t : Side) : t.opp.sign = -t.sign := by cases t <;> norm_num [Side.sign, Side.opp]

theorem side_opp {a : End} {t s : Side} (h : departSide a t = s) : departSide a s.opp = t.opp := by subst h; cases a <;> cases t <;> rfl

/-- **The order at the gate `1` from the pieces of the banks.** -/
theorem order_free (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) {a b : Curve} {σ τ σ' τ' : ℝ} (X : Slb Φ N C (frm Φ z.x) a σ τ)
    (Y : Slb Φ N C (frm Φ (flk Φ z.x z.y Φ.s)) b σ' τ') {P₂ : Set Sph} (hc : IsClosed P₂) (hs : P₂ ⊆ z.P.trace) (hl : z.d.launch ∈ P₂) (hC : P₂ ⊆ up Φ Φ.a '' C)
    (hP : ∀ p ∈ z.P.trace, p ∈ P₂ ∨ p ∈ wal Φ z.y) (hm : ∀ u ∈ Icc 0 τ', frm Φ (flk Φ z.x z.y Φ.s) u ∉ P₂) : Order Φ z 1 N C a b := by
  obtain ⟨φ, V, L, hw, hr⟩ := h.lane
  have S := sit_all G B h L hw hr
  set t := N11_4Sdp.chartSide Φ.i Φ.s with ht
  set η := flk Φ z.x z.y Φ.s with hη
  have s2 := sign_sq t
  have s2' := sign_sq t.opp
  have oE := opp_sign t
  have ew : η.trace = wal Φ z.y := N11_4Sha.flk_wal z.x z.y
  have e0 : φ (pt 0) = tip Φ.a := L.launch.trans (turn_zero _)
  have eg : φ pole = z.d.goal := by rw [L.goal, h.goal, N11_4Ssn.ends_turn]
  have hf : Extended z.d.f half z.d.region := h.good.2.1
  have gp : z.d.f pole = φ pole := eg.symm
  -- the clocks of the two banks on the line of the lane
  obtain ⟨kx, cx, mx, zx, ex⟩ := clk L.chart.2 L.inj s2' (frm_cont Φ z.x) (frm_inj Φ L.mid.2.1) ((frm_zero Φ L.mid.1).trans e0.symm) fun u hu => by
    have h1 : frm Φ z.x u ∈ bank φ t.opp := L.bank_mid ▸ (frm_open Φ z.x).2 ⟨u, hu, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := h1
    exact ⟨t.opp.sign * v, hv, by rw [← mul_assoc, s2', one_mul]; exact e⟩
  obtain ⟨ky, cy, my, zy, ey⟩ := clk L.chart.2 L.inj s2 (frm_cont Φ η) (frm_inj Φ L.simple) ((frm_zero Φ L.chord).trans e0.symm) fun u hu => by
    have h1 : frm Φ η u ∈ bank φ t := L.bank_wall ▸ (frm_open Φ η).2 ⟨u, hu, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := h1
    exact ⟨t.sign * v, hv, by rw [← mul_assoc, s2, one_mul]; exact e⟩
  have ex' : ∀ u ∈ Ico (0 : ℝ) 1, φ (realPt (t.sign * -kx u)) = frm Φ z.x u := fun u hu => by
    rw [← ex u hu, oE]; congr 2; ring
  have mI : ∀ {c d : ℝ}, 0 ≤ c → d < 1 → ∀ u ∈ Icc c d, u ∈ Ico (0 : ℝ) 1 := fun hc hd u hu => ⟨hc.trans hu.1, hu.2.trans_lt hd⟩
  have z0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hσ : σ ∈ Ico (0 : ℝ) 1 := ⟨X.lo, X.lt.trans X.hi⟩
  have hτ : τ ∈ Ico (0 : ℝ) 1 := ⟨X.lo.trans X.lt.le, X.hi⟩
  have hσ' : σ' ∈ Ico (0 : ℝ) 1 := ⟨Y.lo, Y.lt.trans Y.hi⟩
  have hτ' : τ' ∈ Ico (0 : ℝ) 1 := ⟨Y.lo.trans Y.lt.le, Y.hi⟩
  have kx0 : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ kx u := fun u hu => zx ▸ mx.monotoneOn z0 hu hu.1
  have ky0 : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ky u := fun u hu => zy ▸ my.monotoneOn z0 hu hu.1
  have sy : ∀ d ∈ Ico (0 : ℝ) 1, ∀ r ∈ Icc 0 (ky d), ∃ u ∈ Icc 0 d, ky u = r := fun d hd r hr =>
    intermediate_value_Icc hd.1 (cy.mono (mI le_rfl hd.2)) (by rw [zy]; exact hr)
  have sx : ∀ d ∈ Ico (0 : ℝ) 1, ∀ r ∈ Icc 0 (kx d), ∃ u ∈ Icc 0 d, kx u = r := fun d hd r hr =>
    intermediate_value_Icc hd.1 (cx.mono (mI le_rfl hd.2)) (by rw [zx]; exact hr)
  set r₁ := ky τ' with hr₁
  have hr0 : 0 ≤ r₁ := ky0 _ hτ'
  have dV : ∀ p ∈ wal Φ z.y, p ∉ V := fun p hp hv => (N11_4Ssn.comp_sub S.comp hv).2 (Or.inl hp)
  obtain ⟨g, cg, mg, ng, eq, uq, up0, sur⟩ := order (r₁ := r₁) S hf gp hc hs (fun p hp hv => (hP p hp).resolve_right fun k => dV p k hv) (fun r hr k => by
      rcases lt_or_ge r 0 with h0 | h0
      · exact S.miss (t.sign * r) (by rw [← mul_assoc, s2, one_mul]; exact h0) (hs k)
      · obtain ⟨u, hu, e⟩ := sy τ' hτ' r ⟨h0, hr⟩
        rw [← e, ey u (mI le_rfl hτ'.2 u hu)] at k
        exact hm u hu k) hl
  have T : ∀ y : ℝ, t.sign * (t.sign * y) = y := fun y => by rw [← mul_assoc, s2, one_mul]
  have es : sideOf Φ 1 = t.opp := by
    show departSide Φ.a Φ.s.opp = t.opp
    exact side_opp L.side
  have ee : gEnd Φ 1 = Φ.a := rfl
  obtain ⟨κ, c1, m1, a1, b1, q1⟩ := X.clock
  obtain ⟨κ', c2, m2, a2, b2, q2⟩ := Y.clock
  have mκ : ∀ s ∈ I, κ s ∈ Ico (0 : ℝ) 1 := fun s hs => mI X.lo X.hi _ ⟨a1 ▸ m1.monotoneOn I0 hs hs.1, b1 ▸ m1.monotoneOn hs I1 hs.2⟩
  have mκ' : ∀ s ∈ I, κ' s ∈ Icc 0 τ' := fun s hs => ⟨Y.lo.trans (a2 ▸ m2.monotoneOn I0 hs hs.1), b2 ▸ m2.monotoneOn hs I1 hs.2⟩
  have lx : ∀ s ∈ I, -kx (κ s) ≤ r₁ := fun s hs => (neg_nonpos.2 (kx0 _ (mκ s hs))).trans hr0
  have ly : ∀ s ∈ I, ky (κ' s) ≤ r₁ := fun s hs => my.monotoneOn (mI le_rfl hτ'.2 _ (mκ' s hs)) hτ' (mκ' s hs).2
  have uinj : Function.Injective (up Φ Φ.a) := N6_5.dilation_inj (Real.exp_pos _).ne'
  have Lx : N11_4Sqg.Lift Φ z Φ.a a t.opp true 0 (fun s => t.sign * g (-kx (κ s))) := by
    refine ⟨⟨le_rfl, one_pos⟩, ?_, fun s hs => ?_, ?_, fun s hs => ?_⟩
    · exact continuousOn_const.mul (cg.comp ((cx.comp c1 mκ).neg) fun s hs => mem_Iic.2 (lx s hs))
    · rw [oE, neg_mul, T]; exact (neg_pos.2 (ng _ (lx s hs))).le
    · rw [ite_eq_left rfl]
      intro s hs s' hs' hlt
      show t.opp.sign * (t.sign * _) < t.opp.sign * (t.sign * _)
      rw [oE, neg_mul, neg_mul, T, T]
      exact neg_lt_neg (mg (mem_Iic.2 (lx s' hs')) (mem_Iic.2 (lx s hs)) (neg_lt_neg (mx (mκ s hs) (mκ s' hs') (m1 hs hs' hlt))))
    · show z.d.f _ = _
      rw [eq _ (lx s hs), ex' _ (mκ s hs), q1 s hs]
  have Ly : N11_4Sqg.Lift Φ z Φ.a b t.opp false 0 (fun s => t.sign * g (ky (κ' s))) := by
    refine ⟨⟨le_rfl, one_pos⟩, ?_, fun s hs => ?_, ?_, fun s hs => ?_⟩
    · exact continuousOn_const.mul (cg.comp (cy.comp c2 fun s hs => mI le_rfl hτ'.2 _ (mκ' s hs)) fun s hs => mem_Iic.2 (ly s hs))
    · rw [oE, neg_mul, T]; exact (neg_pos.2 (ng _ (ly s hs))).le
    · rw [ite_eq_right (by decide)]
      intro s hs s' hs' hlt
      show t.opp.sign * (t.sign * _) < t.opp.sign * (t.sign * _)
      rw [oE, neg_mul, neg_mul, T, T]
      exact neg_lt_neg (mg (mem_Iic.2 (ly s hs)) (mem_Iic.2 (ly s' hs')) (my (mI le_rfl hτ'.2 _ (mκ' s hs)) (mI le_rfl hτ'.2 _ (mκ' s' hs')) (m2 hs hs' hlt)))
    · show z.d.f _ = _
      rw [eq _ (ly s hs), ey _ (mI le_rfl hτ'.2 _ (mκ' s hs)), q2 s hs]
  have eN : ∀ {c : Curve} {F : ℝ → Sph} {κ : ℝ → ℝ} {v : ℝ}, F (κ 0) = up Φ Φ.a (c.run 0) → κ 0 = v → F v ∈ up Φ Φ.a '' N → c.run 0 ∈ N := by
    intro c F κ v h1 h2 h3
    rw [← h2, h1] at h3
    obtain ⟨q, hq, e⟩ := h3
    exact uinj e ▸ hq
  -- the rest of the line
  have goalC : φ pole ∈ up Φ Φ.a '' C := by
    have := X.inC 1 ⟨X.hi.le, le_rfl⟩
    rwa [frm_one Φ L.mid.1, ← turn_zero, ← h.goal, ← eg] at this
  have fx : ∀ y ≤ g (-kx τ), z.d.f (realPt (t.sign * y)) ∈ up Φ Φ.a '' C := by
    intro y hy
    have h1 : -kx τ ≤ r₁ := (neg_nonpos.2 (kx0 _ hτ)).trans hr0
    obtain ⟨r', h2, rfl⟩ := sur _ h1 y hy
    rw [eq r' (h2.trans h1)]
    have kp : 0 < kx τ := zx ▸ mx z0 hτ (X.lo.trans_lt X.lt)
    have h3 : φ (realPt (t.sign * r')) ∈ z.x.openTrace := by
      rw [← L.bank_mid]
      refine mem_image_of_mem φ ⟨t.sign * r', ?_, rfl⟩
      show 0 < t.opp.sign * (t.sign * r')
      rw [oE, neg_mul, T]; linarith
    obtain ⟨u, hu, e⟩ := (frm_open Φ z.x).1 h3
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    rw [← e]
    refine X.inC u ⟨?_, hu.2.le⟩
    have h4 := ri (L.inj (realPt_mem _) (realPt_mem _) (e.symm.trans (ex' u hu').symm))
    have h5 : r' = -kx u := by have := congrArg (t.sign * ·) h4; simpa only [T] using this
    by_contra k
    have := mx hu' hτ (not_le.1 k)
    linarith
  have fy : ∀ y, g r₁ ≤ y → z.d.f (realPt (t.sign * y)) ∈ up Φ Φ.a '' C := by
    intro y hy
    set q := realPt (t.sign * y) with hq
    have qh : q ∈ closure half := realPt_mem _
    have old : ∀ r ≤ r₁, z.d.f q = φ (realPt (t.sign * r)) → r = r₁ := fun r hr e => by
      have h1 := ri (uq q qh r hr e)
      have h2 : y = g r := by have := congrArg (t.sign * ·) h1; simpa only [T] using this
      by_contra k
      exact absurd (h2 ▸ hy) (not_le.2 (mg (mem_Iic.2 hr) (mem_Iic.2 le_rfl) (lt_of_le_of_ne hr k)))
    have tE : ∀ u ∈ I, z.d.f q = frm Φ η u → z.d.f q ∈ up Φ Φ.a '' C := fun u hu e => by
      rw [e]
      refine Y.inC u ⟨?_, hu.2⟩
      by_contra k
      have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, (not_le.1 k).trans Y.hi⟩
      have h1 := my hu' hτ' (not_le.1 k)
      exact h1.ne (old _ h1.le (e.trans (ey u hu').symm))
    have tW : z.d.f q ∈ wal Φ z.y → z.d.f q ∈ up Φ Φ.a '' C := fun k => by
      rw [← ew] at k
      obtain ⟨u, hu, e⟩ := (frm_trace Φ η).1 k
      exact tE u hu e.symm
    have tP : z.d.f q ∈ z.P.trace → z.d.f q ∈ up Φ Φ.a '' C := fun k => (hP _ k).elim (fun k => hC k) tW
    have tX : z.d.f q ∈ z.x.trace → z.d.f q ∈ up Φ Φ.a '' C := fun k => by
      obtain ⟨u, hu, e⟩ := (frm_trace Φ z.x).1 k
      rcases hu.2.eq_or_lt with rfl | h1
      · rw [frm_one Φ L.mid.1, ← turn_zero, ← h.goal, ← eg] at e
        rw [← e]; exact goalC
      · have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, h1⟩
        have h2 := old _ ((neg_nonpos.2 (kx0 u hu')).trans hr0) (e.symm.trans (ex' u hu').symm)
        have h3 : 0 < r₁ := zy ▸ my z0 hτ' (Y.lo.trans_lt Y.lt)
        linarith [kx0 u hu']
    have side : ∀ u : Side, 0 < u.sign * (t.sign * y) → z.d.f q ∈ up Φ Φ.a '' C := fun u hu => by
      rcases h.banks u (mem_image_of_mem z.d.f ⟨t.sign * y, hu, rfl⟩) with k | k
      · unfold flk at k
        by_cases c : departSide Φ.a u = Φ.s
        · refine tW ?_
          rw [← ew, hη]; unfold flk; rw [ite_eq_left c] at k; rw [ite_eq_left rfl]; exact k
        · rw [ite_eq_right c] at k; exact tX k
      · exact tP k
    rcases lt_trichotomy (Side.left.sign * (t.sign * y)) 0 with k | k | k
    · exact side .right (by rw [show Side.right = Side.left.opp from rfl, opp_sign, neg_mul]; exact neg_pos.2 k)
    · refine hC ?_
      have k' : t.sign * y = 0 := (mul_eq_zero.1 k).resolve_left (N7_3Fin.sign_ne _)
      rw [hq, k', show realPt 0 = pt 0 by simp [realPt]]; exact hl
    · exact side .left k
  unfold Order
  rw [es, ee]
  refine ⟨0, 0, fun s => t.sign * g (-kx (κ s)), fun s => t.sign * g (ky (κ' s)), eN (q1 0 I0) a1 (X.inN σ ⟨X.lo, le_rfl⟩), eN (q2 0 I0) a2 (Y.inN σ' ⟨Y.lo, le_rfl⟩), ?_,
    bk t (g (-kx τ)) ∪ bk t.opp (-g r₁), ?_, union_subset (bk_cl _ _) (bk_cl _ _), ?_, ?_, ?_, ?_, fun _ => Or.inl (Or.inl rfl)⟩
  · rw [ite_eq_right (by decide)]
    refine ⟨Lx, Ly, ?_, fun r h1 h2 => ?_⟩
    · show t.opp.sign * (t.sign * _) ≤ t.opp.sign * (t.sign * _)
      rw [oE, neg_mul, neg_mul, T, T]
      exact neg_le_neg (mg.monotoneOn (mem_Iic.2 (lx 0 I0)) (mem_Iic.2 (ly 0 I0)) ((neg_nonpos.2 (kx0 _ (mκ 0 I0))).trans (ky0 _ (mI le_rfl hτ'.2 _ (mκ' 0 I0)))))
    · have h1 : t.opp.sign * (t.sign * g (ky (κ' 0))) ≤ t.opp.sign * r := h1
      have h2 : t.opp.sign * r ≤ t.opp.sign * (t.sign * g (-kx (κ 0))) := h2
      rw [oE, neg_mul, neg_mul, T, a2] at h1
      rw [oE, neg_mul, neg_mul, T, a1] at h2
      have l1 : ky σ' ≤ r₁ := my.monotoneOn hσ' hτ' Y.lt.le
      obtain ⟨r', h3, h4⟩ := sur _ l1 (t.sign * r) (neg_le_neg_iff.1 h1)
      have h5 : -kx σ ≤ r' := by
        by_contra k
        have := mg (mem_Iic.2 (h3.trans l1)) (mem_Iic.2 ((neg_nonpos.2 (kx0 _ hσ)).trans hr0)) (not_le.1 k)
        linarith
      have h6 := eq r' (h3.trans l1)
      rw [h4, T] at h6
      rw [h6]
      rcases le_total 0 r' with h7 | h7
      · obtain ⟨u, hu, e⟩ := sy σ' hσ' r' ⟨h7, h3⟩
        rw [← e, ey u (mI le_rfl hσ'.2 u hu)]; exact Y.inN u hu
      · obtain ⟨u, hu, e⟩ := sx σ hσ (-r') ⟨by linarith, by linarith⟩
        rw [← neg_neg r', ← e, ex' u (mI le_rfl hσ.2 u hu)]; exact X.inN u hu
  · exact (bk_conn _ _).union pole (Or.inl rfl) (Or.inl rfl) (bk_conn _ _)
  · rintro _ ⟨p, (rfl | ⟨r, hr, rfl⟩) | (rfl | ⟨r, hr, rfl⟩), rfl⟩
    · rw [gp]; exact goalC
    · exact fx r hr
    · rw [gp]; exact goalC
    · rw [oE, show -t.sign * r = t.sign * -r by ring]; exact fy (-r) (by linarith)
  · exact Or.inr (Or.inr ⟨0, by linarith [ng r₁ le_rfl], by simp [realPt]⟩)
  · exact Or.inl (Or.inr ⟨_, by rw [b1], rfl⟩)
  · exact Or.inr (Or.inr ⟨-g r₁, le_rfl, by show realPt (t.sign * g (ky (κ' 1))) = _; rw [b2, oE]; congr 1; ring⟩)

end IGBlueprint.Lib.N11_4Srg
