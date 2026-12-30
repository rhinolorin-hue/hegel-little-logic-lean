/-
《小逻辑》云端局部核查 · 第三阶段
Lean 3.42.1   |   core only   |   ID LL3-Mnn
本合本按模型编号编排，各命名空间使用独立的定义和定理。
局部指本模型抽取并检验的一项原文条件或推理。边界指加严读法、反例或比较。
对读用于定位上下文。复查指旧版已有主检查或带证例项的行块上再作细查。
行号取自本工程固定的电子底本，均从 1 起算。定理逐项定位见 data/links.csv。
局部与边界不等于证明了整行或为原作者确立了现代模型。请连同留白阅读。
-/

/-
LL3-M01 | 有限道路的失败能否排除所有道路
局部 35 593
边界 -
对读 525
复查 -
论题 二序批评从有限范畴不足推到客观认识不可能。§77 第 2 项又写到因只知道一种方法而拒绝全部方法。两段的推理缺口可以同查，所论对象并不相同。
解释 对一个固定问题，把方法放在同一域。T 是已排除者，A 是问题允许的方法，S 是成功者。先让步到最强的局部否定，即 T 中无一成功。考察对所有可能的 S，这一否定何时保证 A 中也无一成功。
结论 一般的精确条件是每个适用方法都不能被证为在 T 外。若 T 的隶属可判定，条件就是 A 包含于 T。这里的必要性针对保真推式，对指定 S 则可能碰巧都失败。
见证 两种方法中，只排除第一种，第二种仍可能成功。另以两个问题展示，不能解决所有问题比对每个问题都失败更弱。
译读 unzureichend 取“不充分”，与 unmöglich 的“不可能”分开。§77 的 keine andere kennt 是所知范围。
留白 模型没有找出通向绝对真理的实际方法。把何者算作适用方法、把何种成绩算作成功，均需另论。
-/
namespace LL3M01

variables {α : Type}

def blocked (T S : α → Prop) : Prop := ∀ x, T x → ¬ S x

-- 构造性精确条件。必要方向把“未受试”本身临时取作成功谓词。
theorem uniform_scope (T A : α → Prop) :
  (∀ S, blocked T S → blocked A S) ↔ (∀ x, A x → ¬ ¬ T x) :=
begin
  split,
  { intros h x hx,
    exact h (λ y, ¬ T y) (λ y ht hn, hn ht) x hx },
  { intros h S fail x hx hs,
    exact h x hx (λ ht, fail x ht hs) }
end

-- 对可判定范围，覆盖恰为上述推式保真的条件。
theorem decidable_scope (T A : α → Prop) (d : ∀ x, decidable (T x)) :
  (∀ S, blocked T S → blocked A S) ↔ (∀ x, A x → T x) :=
begin
  split,
  { intros h x ha,
    cases d x with hn hp,
    { exact false.elim ((uniform_scope T A).mp h x ha hn) },
    { exact hp } },
  { intro h, exact (uniform_scope T A).mpr (λ x ha hn, hn (h x ha)) }
end

-- 受试类不空，且每个受试者失败。更大范围仍有成功者。
theorem untested_success :
  (∃ x : bool, x = ff) ∧ blocked (λ x : bool, x = ff) (λ x, x = tt) ∧
  ¬ blocked (λ _ : bool, true) (λ x, x = tt) :=
begin
  refine ⟨⟨ff,rfl⟩,_,λ h, h tt trivial rfl⟩,
  intros x h k, cases h, cases k
end

-- 限于一条路，它在两个问题上有成有败，因而不能把“不总成功”改成“总不成功”。
theorem not_every_not_none :
  ∃ S : bool → Prop, (¬ ∀ q, S q) ∧ (∃ q, S q) ∧ (∃ q, ¬ S q) :=
begin
  refine ⟨λ q, q = tt, _, ⟨tt,rfl⟩,⟨ff,_⟩⟩,
  { intro h, have c := h ff, cases c },
  { intro h, cases h }
end

end LL3M01

/-
LL3-M02 | 写在书里的、可按其规则推出的、解释者推出的
局部 41
边界 -
对读 37 43 1607
复查 -
论题 二序反对把后人的后承冒称为前人的断言，且追问所借的思想关系能否归给原作者。把“不曾明说”和“不承认此推法”拆成两项检查。
解释 B 是有文献根据的命题，R 是准许的二前提推理，D B R 是只经有限次用 R 所得的结论。R、B 的选定均须举证。比较把规则改为 S 后，是否对每个起点都不越出原闭包。
结论 若要把每个推得项都记作已载明项，充要条件是 B 已对规则封闭。若只要求解释者的推导不超出原可推范围，充要条件是每条新规则在给定它那两个前提时都能由原规则导出。
见证 同样两条起点，允许合并便得新结论，载明集却不含它。改为只准重述前提的规则后，同一结论甚至不可推。
译读 Behauptungen 取“断言”，Folgerungen 取“推得的后果”。此处不把从原则向下展开与回溯深层原则混成历史署名。
留白 示例无历史人物。形式闭包不能发现某位哲学家实际接受的规则，也不能证明一个人曾经或首先说出某句话。
-/
namespace LL3M02

variables {α : Type}
inductive D (B : α → Prop) (R : α → α → α → Prop) : α → Prop
| stated {p} : B p → D p
| infer {p q r} : D p → D q → R p q r → D r

def closed (C : α → Prop) (R : α → α → α → Prop) : Prop :=
  ∀ p q r, C p → C q → R p q r → C r

-- 每份有限推导都留在任何含起点并对规则封闭的集合内。
theorem invariant {B C : α → Prop} {R : α → α → α → Prop}
  (base : ∀ p, B p → C p) (step : closed C R) {p} (d : D B R p) : C p :=
begin
  induction d with a h a b c left right rule ih jh,
  { exact base _ h },
  { exact step _ _ _ ih jh rule }
end

-- 把可推出等同于已表达，精确地要求起点对所取规则封闭。
theorem attribution (B : α → Prop) (R : α → α → α → Prop) :
  (∀ p, D B R p → B p) ↔ closed B R :=
begin
  split,
  { intros h p q r a b u, exact h r (D.infer (D.stated a) (D.stated b) u) },
  { intros h p d, exact invariant (λ _ x, x) h d }
end

def pair (p q x : α) : Prop := x = p ∨ x = q

-- 可保守地使用新规则，当且仅当每条新规则在原系统中已有局部推导。
theorem conservative (R S : α → α → α → Prop) :
  (∀ B : α → Prop, ∀ p, D B S p → D B R p) ↔
  (∀ p q r, S p q r → D (pair p q) R r) :=
begin
  split,
  { intros h p q r u,
    exact h (pair p q) r (D.infer (D.stated (or.inl rfl)) (D.stated (or.inr rfl)) u) },
  { intros h B p d,
    refine invariant (λ _ b, D.stated b) _ d,
    intros x y z dx dy u,
    refine invariant _ _ (h x y z u),
    { intros a ha, cases ha with hx hy,
      { rw hx, exact dx },
      { rw hy, exact dy } },
    { exact λ _ _ _ i j k, D.infer i j k } }
end

inductive topic | left | right | joined
open topic

def record : topic → Prop := pair left right
def combine (p q r : topic) := p = left ∧ q = right ∧ r = joined
def repeat_only (p q r : topic) := r = p ∨ r = q

-- 非空前提和可用的旧规则仍不足以保证新增规则保守。
theorem distinction :
  D record combine joined ∧ ¬ record joined ∧ ¬ D record repeat_only joined :=
begin
  have n : ¬ record joined,
  { intro ha, cases ha with h h, { cases h }, { cases h } },
  refine ⟨D.infer (D.stated (or.inl rfl)) (D.stated (or.inr rfl)) ⟨rfl,rfl,rfl⟩,
    n, λ d, n ((attribution record repeat_only).mpr _ joined d)⟩,
  intros p q r hp hq hr, cases hr with h h,
  { rw h, exact hp },
  { rw h, exact hq }
end

end LL3M02

/-
LL3-M03 | 没有对立实例与两项等同
局部 39
边界 -
对读 57 59
复查 -
论题 二序讨论“在神之中没有善恶的区别”时另说恶被排除。若这一面有善而无恶，能否把它读成善恶相同？
解释 以域内既有只属善的一例又有只属恶的一例刻画两端对举。另以逐点同真同假刻画两个谓词外延相同。域指讨论层面，不把神当成可逐个点算的物。
结论 若该域排除恶，两方不可能都在场。此时两个谓词外延相同恰要求善也无例。因而只要承认一例善，既无对举又不同延。
见证 两个层面均非空，共用一对谓词。在第一个层面上只有善例，在另一个层面上有彼此不同的善恶例。局部无对举不能扩展成所有层面无区别。
译读 Unterschied 在这段论证中取“两端现实地分开”，Einerleiheit 取“划一相同”。两种语义是需检验的解释选择。
留白 对举的出现条件可以被质疑。未刻画实体、样态、情感或自由，未对斯宾诺莎原书的结论作裁决。
-/
namespace LL3M03

variables {α : Type}
def contrast (D G E : α → Prop) : Prop :=
  (∃ x, D x ∧ G x ∧ ¬ E x) ∧ (∃ y, D y ∧ E y ∧ ¬ G y)
def alike (D G E : α → Prop) : Prop := ∀ x, D x → (G x ↔ E x)

-- 同时给出两端不能同场以及谓词同延的精确附加条件。
theorem exclusion (D G E : α → Prop) (h : ∀ x, D x → ¬ E x) :
  ¬ contrast D G E ∧ (alike D G E ↔ ∀ x, D x → ¬ G x) :=
begin
  split,
  { intro c, cases c.2 with y hy, exact h y hy.1 hy.2.1 },
  { split,
    { intros eq x dx gx, exact h x dx ((eq x dx).mp gx) },
    { intros none x dx,
      exact ⟨λ gx, false.elim (none x dx gx), λ ex, false.elim (h x dx ex)⟩ } }
end

-- 善有见证时既无双方实例，也不同延。
theorem one_sided (D G E : α → Prop) (h : ∀ x, D x → ¬ E x)
  (g : ∃ x, D x ∧ G x) : ¬ contrast D G E ∧ ¬ alike D G E :=
begin
  cases g with x hx,
  have a := exclusion D G E h,
  exact ⟨a.1,λ eq, (a.2.mp eq) x hx.1 hx.2⟩
end

inductive item | u | v | w
open item
def domainU (x : item) := x = u
def other (x : item) := x ≠ u
def G (x : item) := x ≠ w
def E (x : item) := x = w

-- 两个互不相交而非空的层面允许不同的对举结果。
theorem separate_domains :
  (¬ contrast domainU G E ∧ ¬ alike domainU G E) ∧ contrast other G E ∧
  (∀ x, domainU x → ¬ other x) :=
begin
  refine ⟨one_sided domainU G E _ ⟨u,rfl,_⟩, ⟨⟨v,_,_,_⟩, ⟨w,_,rfl,λ h, h rfl⟩⟩, λ x h n, n h⟩,
  { intros x h a, have wrong : u = w := eq.trans (eq.symm h) a, cases wrong },
  all_goals { intro h, cases h }
end

end LL3M03

/-
LL3-M04 | §6 的两句自引与谓词的偷换
局部 121 125
边界 -
对读 123 129 1051
复查 127
论题 L125 与 L127 是自引的一对方向。L121 已从广义定在中分出配称为现实者，L129 继续说明词义。能否只靠对句就把范围放宽到一切现存者？
解释 R、W、D 依次是合乎理性、具有强调意义的现实性、处在广义定在范围。对句作为一对逐对象假设。另取 W 包含于 D，先不规定哪些 D 能算 W。外在尺度一段另用“真的哲学须符合经验”这一必要条件读法。
结论 只就第一方向，R 到 D 的过渡只需在 R 所及处有 W 到 D。给定对句，两方向都换成 D 成立恰要求 D 与 W 同延。外在检验可以否决不符合者，不能由通过检验就保证为真。
见证 两个现存者中恰有一个具有现实性且合乎理性。两句均成立，扩张后的第二方向失败。同一结构还显示符合尺度的对象可以多于真的对象。
译读 vernünftig 译“合乎理性”，wirklich 译“现实的”。Dasein 此处借广义“定在”标注，不拿它替换书中一切 Existenz。
留白 暂借外延语义，保留原句为前提。没有证明理性必然实现，也没有推出关于政治制度的正当性判断。旧 Grid.S006 合并两向，Grid.E025 另测由存在回推现实性。
-/
namespace LL3M04

variables {α : Type}
def pair (R W : α → Prop) : Prop :=
  (∀ x, R x → W x) ∧ (∀ x, W x → R x)

-- 对第一方向精确限定需要放宽谓词的位置。
theorem forward (R W D : α → Prop) (h : ∀ x, R x → W x) :
  (∀ x, R x → D x) ↔ ∀ x, R x → W x → D x :=
⟨λ k x r _, k x r, λ k x r, k x r (h x r)⟩

-- 若要求放宽对每种可能的 R 都可靠，所需范围条件恰好提升到全部 W。
theorem uniform_forward (W D : α → Prop) :
  (∀ R : α → Prop, (∀ x, R x → W x) → ∀ x, R x → D x) ↔
  (∀ x, W x → D x) :=
⟨λ all, all W (λ _ w,w), λ sub R h x r, sub x (h x r)⟩

-- 不预设哪一边外延较宽。替换后仍有两向恰要求新旧谓词同延。
theorem replacement (R W D : α → Prop) (h : pair R W) :
  pair R D ↔ pair W D :=
⟨λ k, ⟨λ x w, k.1 x (h.2 x w), λ x d, h.1 x (k.2 x d)⟩,
 λ k, ⟨λ x r, k.1 x (h.1 x r), λ x d, h.2 x (k.2 x d)⟩⟩

-- 给定严格多出来的定在例，直接提取被扩张方向的失败见证。
theorem strict_extension (R W D : α → Prop) (h : pair R W)
  (sub : ∀ x, W x → D x) (extra : ∃ x, D x ∧ ¬ W x) :
  (∀ x, R x → D x) ∧ (∃ x, D x ∧ ¬ R x) :=
begin
  cases extra with x hx,
  exact ⟨λ t r, sub t (h.1 t r), x, hx.1, λ r, hx.2 (h.1 x r)⟩
end

-- 外在尺度的否决方向。没有使用逆命题。
theorem veto (T Pass : α → Prop) (needed : ∀ p, T p → Pass p)
  (p : α) (failure : ¬ Pass p) : ¬ T p :=
λ t, failure (needed p t)

def narrow (x : bool) : Prop := x = tt
def wide (_ : bool) : Prop := true

-- 原对句非空成立，扩大后有显式反例。宽条件也不能单独作充分检验。
theorem populated :
  pair narrow narrow ∧ (∃ x, narrow x) ∧ (∀ x, narrow x → wide x) ∧
  (∃ x, wide x ∧ ¬ narrow x) ∧ ¬ pair narrow wide :=
begin
  have n : ¬ narrow ff := by intro h; cases h,
  exact ⟨⟨λ x r,r,λ x w,w⟩,⟨tt,rfl⟩,λ _ _,trivial,⟨ff,trivial,n⟩, λ h,n (h.2 ff trivial)⟩
end

end LL3M04

/-
LL3-M05 | 改造范畴时怎样辨认保留了什么
局部 -
边界 147
对读 155 207 1587
复查 -
论题 §9 同说保存和改造。若把“保存”加强为新体系既不删去旧规律，也不在旧语言中额外强加一条普遍规律，这要满足什么？
解释 旧情形 X、新情形 Y 各有允许条件 A、B。遗忘新增范畴后用 f 从 Y 回到 X。旧语言故意取强，允许谈 X 上任意谓词。规律是在全部允许情形上成立的谓词。
结论 全部旧规律在新体系下仍有效，当且仅当每个允许的新情形都投到允许的旧情形。反向不添旧规律，当且仅当每个允许的旧情形都至少有一个允许的扩充。
见证 加入一个二值坐标且不限制它，两向均成立，仍能区分旧语言完全相同的两种新情形。若只保留旧坐标为真的情形，仍不丢旧规律，却多出一条旧语言的规律。
译读 konserviert 译“保存”，umformend 译“改造形式”。语词没有在本段规定现代逻辑中的保守扩张。
留白 这是一项对照试验。若旧语言不能定义全部谓词，必要性证明中的像集也许无法表达。黑格尔是否承认固定的旧语义投影仍是问题。
-/
namespace LL3M05

variables {X Y : Type}
def law (A : X → Prop) (P : X → Prop) := ∀ x, A x → P x
def retain (A : X → Prop) (B : Y → Prop) (f : Y → X) :=
  ∀ P : X → Prop, law A P → law B (λ y, P (f y))
def reflect_law (A : X → Prop) (B : Y → Prop) (f : Y → X) :=
  ∀ P : X → Prop, law B (λ y, P (f y)) → law A P

-- 遗忘的合法性恰好刻画不丢失旧规律。
theorem retention (A : X → Prop) (B : Y → Prop) (f : Y → X) :
  retain A B f ↔ (∀ y, B y → A (f y)) :=
⟨λ h, h A (λ x a,a), λ h P u y b, u (f y) (h y b)⟩

-- 必要方向以“有允许扩充”为测试谓词。充分方向逐个提取扩充。
theorem expansion (A : X → Prop) (B : Y → Prop) (f : Y → X) :
  reflect_law A B f ↔ ∀ x, A x → ∃ y, B y ∧ f y = x :=
begin
  split,
  { intro h,
    exact h (λ x, ∃ y, B y ∧ f y = x) (λ y b, ⟨y,b,rfl⟩) },
  { intros h P u x a, cases h x a with y k,
    exact k.2 ▸ (show P (f y), from u y k.1) }
end

def allX (_ : bool) : Prop := true
def allY (_ : bool × bool) : Prop := true
def keep (y : bool × bool) := y.1
def limit (y : bool × bool) := y.1 = tt

-- 不改变旧语言的规律也可以有新区别。
theorem genuine_new_feature :
  retain allX allY keep ∧ reflect_law allX allY keep ∧
  ∃ y z : bool × bool, allY y ∧ allY z ∧ keep y = keep z ∧ y.2 ≠ z.2 :=
begin
  refine ⟨(retention _ _ _).mpr (λ _ _,trivial),
    (expansion _ _ _).mpr (λ x _,⟨(x,ff),trivial,rfl⟩),
    (ff,ff),(ff,tt),trivial,trivial,rfl,_⟩,
  intro h, cases h
end

-- 允许的新情形非空。单方面保存不能排除在旧坐标上增加限制。
theorem one_way :
  (∃ y, limit y) ∧ retain allX limit keep ∧ ¬ reflect_law allX limit keep :=
begin
  refine ⟨⟨(tt,ff),rfl⟩,(retention _ _ _).mpr (λ _ _,trivial),_⟩,
  intro h, have wrong : ff = tt := h (λ x, x = tt) (λ _ b,b) ff trivial,
  cases wrong
end

end LL3M05

/-
LL3-M06 | 分科图上的过渡能否逐步落实
局部 -
边界 207
对读 201 203 205 1655
复查 -
论题 §18 末批评只把分部静置并列。即使给表加上箭头，仍要问同一部内不同出发点能否接续同一过渡。
解释 x 表示一次具体考察所处的状态，f x 为分科标签，R 为有根据的一步。标签箭头只要求存在一对状态见证。路径记录起点之后逐步所到的标签，起点的具体状态须固定。
结论 每条有限标签路径都能从每个相应状态落实，当且仅当同标签的状态可以逐步匹配对方的每个后继标签。必要方向只用一步，充分方向对路径归纳。
见证 甲能到乙一，乙二能到丙。两条箭头各有根据，乙一与乙二却不能交换使用。合并为乙以后才出现不可落实的两步路径。
译读 fließendes Moment 译“流动环节”。可接续性只是一项检查，不能把分科的进展直接等同于图上行走。
留白 甲乙丙无学科实指。即使路径全可落实，也未证明向更高领域过渡的必然根据。旧 Grid.M018 只问静态分类。
-/
namespace LL3M06

variables {X C : Type}
def shadow (f : X → C) (R : X → X → Prop) (a b : C) : Prop :=
  ∃ x y, f x = a ∧ f y = b ∧ R x y

inductive trace (f : X → C) (R : X → X → Prop) : X → list C → Prop
| stop (x) : trace x []
| step (x y) (l) : R x y → trace y l → trace x (f y :: l)

def match_next (f : X → C) (R : X → X → Prop) :=
  ∀ x u v, f u = f x → R u v → ∃ y, R x y ∧ f y = f v

-- 具体路径必能投影成标签路径。
theorem forget (f : X → C) (R : X → X → Prop) {x l} (t : trace f R x l) :
  trace id (shadow f R) (f x) l :=
begin
  induction t with a a b w h tail ih,
  { exact trace.stop _ },
  { exact trace.step _ (f b) w ⟨a,b,rfl,rfl,h⟩ ih }
end

-- 第一条边必须有一个可接上余下路径的具体见证。
theorem head_step (f : X → C) (R : X → X → Prop) {x c l}
  (t : trace f R x (c::l)) : ∃ y, R x y ∧ f y = c ∧ trace f R y l :=
begin
  cases t with _ _ y _ h ts, exact ⟨y,h,rfl,ts⟩
end

-- 在每个起点提升所有有限路径与逐步匹配等价。
theorem exact_lifting (f : X → C) (R : X → X → Prop) :
  (∀ x l, trace id (shadow f R) (f x) l → trace f R x l) ↔ match_next f R :=
begin
  split,
  { intros lift x u v hx e,
    have p : trace id (shadow f R) (f x) [f v] :=
      trace.step _ (f v) [] ⟨u,v,hx,rfl,e⟩ (trace.stop _),
    cases head_step f R (lift x _ p) with y h,
    exact ⟨y,h.1,h.2.1⟩ },
  { intro matching,
    have build : ∀ a l, trace id (shadow f R) a l → ∀ x, f x = a → trace f R x l,
    { intros a l h,
      induction h with a a b l e tail ih,
      { intros x hx, exact trace.stop x },
      { intros x hx, cases e with u rest, cases rest with v ev,
        cases matching x u v (ev.1.trans hx.symm) ev.2.2 with y hy,
        have eqb := hy.2.trans ev.2.1,
        change trace f R x (b :: l),
        rw ← eqb,
        exact trace.step _ y l hy.1 (ih y eqb) } },
    exact λ x l t, build (f x) l t x rfl }
end

inductive point | a | b1 | b2 | c
inductive label | A | B | Cc
open point label
def tag : point → label
| a := A | b1 := B | b2 := B | c := Cc
inductive edge : point → point → Prop
| first : edge a b1
| second : edge b2 c

-- 只在粗分科图中出现的两步。
theorem broken_middle :
  trace id (shadow tag edge) A [B,Cc] ∧ ¬ trace tag edge a [B,Cc] :=
begin
  refine ⟨trace.step A B [Cc] ⟨a,b1,rfl,rfl,edge.first⟩
    (trace.step B Cc [] ⟨b2,c,rfl,rfl,edge.second⟩ (trace.stop Cc)),_⟩,
  intro path, cases head_step tag edge path with y h,
  cases h with e rest, cases e,
  cases head_step tag edge rest.2 with z hd, cases hd.1
end

end LL3M06

/-
LL3-M07 | 内部一致、逐项相容和联合相容
局部 313
边界 415
对读 303 311 417
复查 -
论题 §33 作条件让步。即使真理只问有无矛盾，仍须先检查具体概念内各规定能否同在。若只把每项同主词分别比较，会遗漏什么？
解释 一种解释 x 是同一份取值。A x 是主词条件，F i x 是第 i 项规定。联合可满足要求同一份取值满足全部要求。这里故意采用一致性的语义检验，不预断辩证矛盾的含义。
结论 联合可满足要求概念内部可满足。用经典反证还可以证明，对所有主词，逐项相容足以推出联合相容，当且仅当有一项蕴涵所有其余规定。必要方向作为一般原理已蕴涵排中律。若有两份穷尽的有限名单及逐点判定，或只求排除联合不可能，有构造性证明。
见证 两个独立位取值，三项要求为首位真、次位真、两位不同时真。逐对均有解，三项无公共解。删去任一项恢复有解，却同时允许违反所删项的解。
译读 innerer Widerspruch 取“内部矛盾”。该处的 wenn 带让步，不能据此把作者的全部真理论约化为可满足性。
留白 仅检验同一解释下的联合要求。消除冲突的办法是否保留原来关切的内容，还须独立指定保留准则。
-/
namespace LL3M07

variables {X I : Type}

def together (A : X → Prop) (F : I → X → Prop) : Prop :=
  ∃ x, A x ∧ ∀ i, F i x
def separate (A : X → Prop) (F : I → X → Prop) : Prop :=
  ∀ i, ∃ x, A x ∧ F i x

-- 任何主词上的实现，都以各规定的共同可实现性为必要条件。
theorem internal (A : X → Prop) (F : I → X → Prop) (h : together A F) :
  (∃ x, ∀ i, F i x) ∧ separate A F :=
begin
  cases h with x hx, exact ⟨⟨x,hx.2⟩,λ i, ⟨x,hx.1,hx.2 i⟩⟩
end

-- 存在能控制其余各项的一项，就能沿用该项的具体见证。
theorem controlling (F : I → X → Prop) (k : I) (dominates : ∀ x, F k x → ∀ i, F i x)
  (A : X → Prop) (h : separate A F) : together A F :=
begin
  cases h k with x hx, exact ⟨x,hx.1,dominates x hx.2⟩
end

-- 构造性的负面判据。考察那些没有任何公共解的主词。
theorem obstruction (F : I → X → Prop) :
  (∀ A : X → Prop, separate A F → ¬ ¬ together A F) ↔
  ¬ (∀ i, ∃ x, F i x ∧ ¬ (∀ j, F j x)) :=
begin
  split,
  { intros h bad,
    have each : separate (λ x, ¬ (∀ j,F j x)) F,
    { intro i, cases bad i with x hx, exact ⟨x,hx.2,hx.1⟩ },
    apply h _ each, intro a, cases a with x hx, exact hx.1 hx.2 },
  { intros h A sep none, apply h, intro i,
    cases sep i with x hx, exact ⟨x,hx.2,λ all,none ⟨x,hx.1,all⟩⟩ }
end

-- 把经典步骤的强度显式写成前提，得到一般判据的必要方向。
theorem via_em (em : ∀ p : Prop, p ∨ ¬p) (F : I → X → Prop)
  (h : ∀ A : X → Prop, separate A F → together A F) :
  ∃ k, ∀ x, F k x → ∀ i, F i x :=
begin
  have nn : ∀ P : Prop, ¬ ¬ P → P,
  { intros P hP, cases em P with y n, exact y, exact false.elim (hP n) },
  have safe := (obstruction F).mp (λ A each none, none (h A each)),
  apply nn, intro n, apply safe, intro i, apply nn, intro bad,
  apply n, refine ⟨i,_⟩,
  intros x hx, refine nn _ _, intro notall, exact bad ⟨x,hx,notall⟩
end

-- 即使两域非空、单次满足性可判，一般的必要方向已能推出排中律。
theorem cost :
  (∀ (Y J : Type) (G : J → Y → Prop),
    nonempty Y → nonempty J → (∀ j y, G j y ∨ ¬ G j y) →
    (∀ A : Y → Prop, separate A G → together A G) →
    ∃ k, ∀ y, G k y → ∀ j, G j y) ↔
  (∀ p : Prop, p ∨ ¬p) :=
begin
  split,
  { intros schema P,
    let S := {x : unit // P},
    let G : option S → unit → Prop := λ j y, j = none,
    have dec : ∀ j y, G j y ∨ ¬ G j y,
    { intros j y, cases j with u, exact or.inl rfl, right, intro e, cases e },
    have rule : ∀ A : unit → Prop, separate A G → together A G,
    { intros A sep, cases sep none with x hx,
      refine ⟨x,hx.1,_⟩, intro i, cases sep i with w hw, exact hw.2 },
    cases schema unit (option S) G ⟨()⟩ ⟨none⟩ dec rule with k hk,
    cases k with u,
    { right, intro p, have e : some (⟨(),p⟩ : S) = none := hk () rfl (some ⟨(),p⟩),
      cases e },
    { exact or.inl u.property } },
  { intros em Y J G hy hj dec rule, exact via_em em G rule }
end

-- 在有限名单上遍历。每步要么通过，要么带回一个可核验的见证。
theorem inspect {Y : Type} (ok bad : Y → Prop)
  (step : ∀ y, ok y ∨ bad y) (l : list Y) :
  (∀ y, y ∈ l → ok y) ∨ (∃ y, y ∈ l ∧ bad y) :=
begin
  induction l with v vs ih,
  { left, intros y hy, cases hy },
  { cases step v with yes no,
    { cases ih with all witness,
      { left, intros y hy, cases list.eq_or_mem_of_mem_cons hy with eq htail,
        { cases eq, exact yes }, { exact all y htail } },
      { cases witness with w hw,
        right, exact ⟨w,list.mem_cons_of_mem v hw.1,hw.2⟩ } },
    { right, exact ⟨v,list.mem_cons_self _ _,no⟩ } }
end

-- 有可遍历的两份穷尽名单及逐点判定时，逐项到联合的判据可构造地恢复。
theorem finite_control (F : I → X → Prop)
  (is : list I) (xs : list X) (ci : ∀ i, i ∈ is) (cx : ∀ x, x ∈ xs)
  (test : ∀ i x, F i x ∨ ¬ F i x) :
  (∀ A : X → Prop, separate A F → together A F) ↔
  (∃ k, ∀ x, F k x → ∀ i, F i x) :=
begin
  let controls : I → Prop := λ k, ∀ x, F k x → ∀ i, F i x,
  let misses : I → Prop := λ k, ∃ x, F k x ∧ ¬ (∀ i, F i x),
  have per : ∀ k, misses k ∨ controls k,
  { intro k,
    let good : X → Prop := λ x, F k x → ∀ i, F i x,
    let bad : X → Prop := λ x, F k x ∧ ¬ (∀ i, F i x),
    have step : ∀ x, good x ∨ bad x,
    { intro x,
      cases test k x with yes no,
      { cases inspect (λ i, F i x) (λ i, ¬ F i x) (λ i, test i x) is with all some,
        { left, exact λ h i, all i (ci i) },
        { cases some with w hw, right, exact ⟨yes,λ h,hw.2 (h w)⟩ } },
      { left, exact λ h,false.elim (no h) } },
    cases inspect good bad step xs with all some,
    { right, exact λ x,all x (cx x) },
    { cases some with w hw, left, exact ⟨w,hw.2⟩ } },
  split,
  { intro rule,
    cases inspect misses controls per is with all some,
    { have safe := (obstruction F).mp (λ A each none, none (rule A each)),
      exact false.elim (safe (λ i,all i (ci i))) },
    { cases some with w hw, exact ⟨w,hw.2⟩ } },
  { intro h, cases h with i hi, exact controlling F i hi }
end

-- 一般的存在判据在此调用排中律。无需给每项同时选出见证。
theorem uniform_test (F : I → X → Prop) :
  (∀ A : X → Prop, separate A F → together A F) ↔
  (∃ k, ∀ x, F k x → ∀ i, F i x) :=
begin
  split,
  { exact via_em classical.em F },
  { intro h, cases h with i hi, exact controlling F i hi }
end

-- 固定一个主词时，两项可以联合实现，却没有任何一项能控制另一项。
theorem fixed_subject :
  let G : bool → option bool → Prop := λ i x, x ≠ some i in
  together (λ x, true) G ∧ ¬ (∃ k, ∀ x, G k x → ∀ i, G i x) :=
begin
  split,
  { refine ⟨none,trivial,_⟩, intros i e, cases e },
  { intro h, cases h with k hk, cases k,
    { have hn : (some tt : option bool) ≠ some ff := λ e, bool.no_confusion (option.some.inj e),
      exact hk (some tt) hn tt rfl },
    { have hn : (some ff : option bool) ≠ some tt := λ e, bool.no_confusion (option.some.inj e),
      exact hk (some ff) hn ff rfl } }
end

inductive req | first | second | limit
open req
def holds : req → (bool × bool) → Prop
| first x := x.1 = tt
| second x := x.2 = tt
| limit x := ¬ (x.1 = tt ∧ x.2 = tt)

-- 三项没有共同的真值赋值。
theorem no_joint : ¬ (∃ x, ∀ i, holds i x) :=
begin
  intro h, cases h with x hs, exact hs limit ⟨hs first,hs second⟩
end

-- 每次恰好删掉一项，两项有解，并可指明一个违反所删项的解。
theorem every_deletion (k : req) :
  ∃ x, (∀ i, i ≠ k → holds i x) ∧ ¬ holds k x :=
begin
  cases k,
  { refine ⟨(ff,tt),_,_⟩,
    { intro i, cases i,
      { intro h, exact false.elim (h rfl) },
      { intro h, exact rfl },
      { intros _ h, cases h.1 } },
    { intro h, cases h } },
  { refine ⟨(tt,ff),_,_⟩,
    { intro i, cases i,
      { intro h, exact rfl },
      { intro h, exact false.elim (h rfl) },
      { intros _ h, cases h.2 } },
    { intro h, cases h } },
  { refine ⟨(tt,tt),_,λ h,h ⟨rfl,rfl⟩⟩,
    intro i, cases i, { intro h, exact rfl }, { intro h, exact rfl },
    { intro h, exact false.elim (h rfl) } }
end

end LL3M07

/-
LL3-M08 | 经验之内和经验整体的两次划界
局部 367
边界 -
对读 363 375 387
复查 -
论题 §41 先在经验内把普遍必然要素称为客观，随后把经验整体归在主观一侧。承认前一句时还能采用后一句吗？
解释 E 为属于经验，N 为在经验中起普遍必然作用。内部客观项满足 E 和 N，外部比较中主观项满足 E。每次比较各有自己的客观谓词。只约束所说的正例和反例，不假设两类都穷尽。
结论 要用同一个无下标谓词同时标正例 P、排除反例 Q，充要条件是两者不相交。若经验内有一个客观要素，这个合并就失败。带比较层次的两个判定能同时满足。
见证 例中区分印象、规律与域外项。规律在第一次划界中判为客观，在第二次中不判为客观。两次客观一侧都非空。
译读 innerhalb der Erfahrung 是“在经验内部”。这里只检验黑格尔所述的用词转移。
留白 没有把经验外的对象都判作已知的物自身。康德自己的客观有效性论证需要另据原书评估。
-/
namespace LL3M08

variables {X : Type}
def separates (P Q O : X → Prop) :=
  (∀ x, P x → O x) ∧ (∀ x, Q x → ¬ O x)

-- 一套判定同时容纳两组要求的充要条件。
theorem one_index (P Q : X → Prop) :
  (∃ O, separates P Q O) ↔ (∀ x, P x → ¬ Q x) :=
begin
  split,
  { intro h, cases h with O sep, exact λ x p q, sep.2 x q (sep.1 x p) },
  { intro h, exact ⟨P,λ x p,p,λ x q p,h x p q⟩ }
end

-- 有一项经验内的普遍必然要素便不能消去比较层次。
theorem collision (E N : X → Prop) (h : ∃ x, E x ∧ N x) :
  ¬ (∃ O, separates (λ x, E x ∧ N x) E O) :=
begin
  cases h with x hx, intro s, exact (one_index _ _).mp s x hx hx.1
end

inductive example_item | impression | rule | outside
open example_item

def exp (x : example_item) := x ≠ outside
def inner (x : example_item) := x = rule
def outer (x : example_item) := x = outside

-- 两个范围的要求分别满足，域外项只是逻辑占位。
theorem two_indices :
  separates inner (λ x,x = impression) inner ∧
  separates outer exp outer ∧ exp rule ∧ inner rule ∧ ¬ outer rule :=
begin
  refine ⟨⟨λ x p,p,_⟩,⟨λ x p,p,λ x n,n⟩,_,rfl,_⟩,
  { intros x h r, cases h, cases r },
  { intro h, cases h },
  { intro h, cases h }
end

end LL3M08

/-
LL3-M09 | 一个统一条件能选出特定的分类吗
局部 -
边界 375 377
对读 367 417
复查 -
论题 §42 从杂多在一个意识中的统合，转问如何取得有规定的范畴。只保留共同归属而不准偷偷借用项目名称，能够选出一种非平凡的分类吗？
解释 暂把杂多看作可判等的项目，同属一个意识，未附次序或其他关系。把分类试作等价关系 R。由这点信息唯一决定的分类至少应在任意交换两个名字后不变。证明只要求对自逆改名不变。
结论 如有两个不同项目同类，则在这种对称性下所有项目同类。如无任何不同项目同类，则同类恰为相等。要介于两者之间就须打破上述对称性。两分支分别证明，无须判断一般关系是否真有合并对。
见证 三个项目都归一处。分别按是否为甲、是否为乙可得两个非平凡分组，且对同一对项目作相反判断。任一分组都使用了额外区别。
译读 Apperzeption 取“统觉”，不把它的全部功能译作分组。empirisch angegeben 在这里关乎一张表如何获得。
留白 等价分类与全体改名不变都是实验规定。若综合行动自身带有次序、判断形式或更多结构，定理的前提就要重查。没有据此驳倒康德的范畴演绎。
-/
namespace LL3M09

variables {X : Type} [decidable_eq X]

def swap (a b x : X) := if x = a then b else if x = b then a else x

-- 交换在左端和右端的计算。
theorem swap_left (a b : X) : swap a b a = b :=
if_pos rfl

-- 即使两端重合，第二个计算式也成立。
theorem swap_right (a b : X) : swap a b b = a :=
begin
  by_cases e : b = a,
  { subst b, exact swap_left a a },
  { unfold swap, rw [if_neg e,if_pos rfl] }
end

-- 其余位置固定。
theorem swap_fixed (a b x : X) (n : x ≠ a) (m : x ≠ b) : swap a b x = x :=
begin
  unfold swap, rw [if_neg n,if_neg m]
end

-- 交换是自逆的，因而也是双射。
theorem twice (a b : X) : ∀ x, swap a b (swap a b x) = x :=
begin
  intro x, by_cases h : x = a,
  { subst x, rw [swap_left,swap_right] },
  { by_cases k : x = b,
    { subst x, rw [swap_right,swap_left] },
    { rw [swap_fixed a b x h k,swap_fixed a b x h k] } }
end

def invariant (R : X → X → Prop) :=
  ∀ f : X → X, (∀ x, f (f x) = x) → ∀ x y, R x y → R (f x) (f y)

-- 交换第二项与任一不同于第一项的项目，迫使第一项和该项目同类。
theorem collapse (R : X → X → Prop)
  (reflR : ∀ x, R x x) (symR : ∀ x y, R x y → R y x)
  (transR : ∀ x y z, R x y → R y z → R x z) (rename : invariant R)
  (a b : X) (diff : a ≠ b) (link : R a b) : ∀ x y, R x y :=
begin
  have all : ∀ x, R a x,
  { intro x, by_cases h : a = x,
    { rw ← h, exact reflR a },
    { have u := rename (swap b x) (twice b x) a b link,
      rw [swap_fixed b x a diff h,swap_left] at u, exact u } },
  exact λ x y, transR x a y (symR a x (all x)) (all y)
end

-- 不合并任何不同项目的反身关系只剩相等。
theorem discrete (R : X → X → Prop) (reflR : ∀ x, R x x)
  (no_pair : ∀ x y, x ≠ y → ¬ R x y) : ∀ x y, R x y ↔ x = y :=
begin
  intros x y, split,
  { intro r, by_cases h : x = y, { exact h }, { exact false.elim (no_pair x y h r) } },
  { intro h, rw h, exact reflR y }
end

inductive item | a | b | c
open item
def owner (_ : item) := ()
def group (p x y : item) := (x = p ↔ y = p)

-- 同属一个单位的三个项目容许两种按指名项作出的不同分组。
theorem different_groups :
  (∀ x y, owner x = owner y) ∧ group a b c ∧ ¬ group b b c ∧
  group b a c ∧ ¬ group a a c :=
begin
  have ab : a ≠ b := by intro h; cases h,
  have ba : b ≠ a := by intro h; cases h,
  have ca : c ≠ a := by intro h; cases h,
  have cb : c ≠ b := by intro h; cases h,
  exact ⟨λ _ _,rfl,⟨λ h,false.elim (ba h),λ h,false.elim (ca h)⟩,λ h,cb (h.mp rfl),
    ⟨λ h,false.elim (ab h),λ h,false.elim (cb h)⟩,λ h,ca (h.mp rfl)⟩
end

end LL3M09

/-
LL3-M10 | 全部抽去、取出一项、合成一项
局部 387
边界 833 859 1587
对读 385 863
复查 -
论题 §44 把空余也认作抽象活动的产物。§115 分出抽取一项和把不同规定收为一项两条途径。两条途径丢失的信息是否相同？
解释 一份内容是在规定位置 I 上给出的谓词。K 指留下的位置。只比较 K 内的逐项真值。另以“至少一项成立”为把多项压成一项的一种试译。空余只限制还能查到哪些规定。
结论 对任意输入，保留 K 后的一致总能保证保留 L 后的一致，当且仅当 L 的每一项都在 K。全部抽去使任意输入无法再靠这些位置区分，仍不妨认识所执行的操作。
见证 对两个位置，取首项和取至少一项互不决定。两个反例都给出具体内容。固定一个有正项的输入，保留全部与只留一项仍可有相同可见结果，故结果不能自行报告其产生过程。
译读 weggelassen 是略去，zusammengezogen 是收合。caput mortuum 在这里指抽象后空余的结果。
留白 存在量化只是收合的一个候选操作。证明没有把物自身归成无物，也未把本质等同于抽掉谓词的剩余。
-/
namespace LL3M10

variables {I : Type}
def same (K f g : I → Prop) := ∀ i, K i → (f i ↔ g i)
def visible (K f : I → Prop) (i : I) := K i ∧ f i

-- 在容许一切输入时，两个删减操作的可比较性恰由所留位置的包含给出。
theorem order (K L : I → Prop) :
  (∀ f g, same K f g → same L f g) ↔ (∀ i, L i → K i) :=
begin
  split,
  { intros h i li,
    have agree : same K (λ _,true) K := λ j kj, ⟨λ _,kj, λ _,trivial⟩,
    exact (h _ _ agree i li).mp trivial },
  { exact λ sub f g eq i li, eq i (sub i li) }
end

-- 完全抽去时，逐规定的剩余观察不再区别任何输入。
theorem total_loss (f g : I → Prop) : same (λ _,false) f g :=
λ i e, false.elim e

-- 输入含正项且输出保留它。仅看输出仍无法判断另一处是本来不成立还是被删去。
theorem origin_not_reported :
  ∃ K L f : bool → Prop, (∃ i, K i ∧ ¬ L i) ∧ (∃ i, K i ∧ L i ∧ f i) ∧
  ∀ i, visible K f i ↔ visible L f i :=
begin
  refine ⟨λ _,true, λ i, i = tt, λ i, i = tt, ⟨ff,trivial,_⟩,
    ⟨tt,trivial,rfl,rfl⟩, λ i, ⟨λ h,⟨h.2,h.2⟩, λ h,⟨trivial,h.2⟩⟩⟩,
  intro h, cases h
end

def pick (f : bool → Prop) := f ff
def merge (f : bool → Prop) := ∃ i, f i

-- 单取首项会遗漏另一位置，因而不能保证知道合并结果。
theorem pick_loses_merge :
  ∃ f g, (pick f ↔ pick g) ∧ merge f ∧ ¬ merge g :=
begin
  refine ⟨λ i, i = tt, λ _, false, ⟨_,λ h,false.elim h⟩, ⟨tt,rfl⟩,_⟩,
  { intro h, cases h },
  { intro h, cases h with i hi, exact hi }
end

-- 合并同样会遗漏首项的辨别。
theorem merge_loses_pick :
  ∃ f g, (merge f ↔ merge g) ∧ pick f ∧ ¬ pick g :=
begin
  refine ⟨λ i, i = ff, λ i, i = tt, ⟨λ _,⟨tt,rfl⟩,λ _,⟨ff,rfl⟩⟩, rfl,_⟩,
  intro h, cases h
end

end LL3M10

/-
LL3-M11 | 有了不符，责任便已分明吗
局部 409
边界 -
对读 405 407 415
复查 -
论题 §47 说思想与现象不完全对应时，先有一个把哪方看成有缺陷的选择。单由差异，到底能判定什么？
解释 在一个有争议的规定上，思想给 t、显现给 p。把正确者暂作同一参照 z，t 与 p 不同。A 指额外材料尚允许的参照。所谓判定为错，是对所有还允许的参照都不符。
结论 双方不能同时等于同一参照。要由现有证据判一方错，恰须排除它所报的值。若两值都还可用，各自都可能是对的，不能给任何一方单独定错。排除一方也未保证另一方正确。
见证 参照域另含第三值时，存在两方都错的情形。把参照限定为前两值之一，才排除这个反例。
译读 mangelhaft 是“有缺陷的”。把它收窄为一个规定上的不符合，只作归责问题的试验。
留白 两种报告可比较、且有同一参照均是模型条件。没有裁定灵魂实体性问题，也没替黑格尔或康德给出真理标准。
-/
namespace LL3M11

variables {X : Type}
def ruled_out (A : X → Prop) (t : X) : Prop := ∀ z, A z → t ≠ z

-- 在同一参照下，不能同时正确。这个否定不指明哪方有错。
theorem mismatch (t p : X) (h : t ≠ p) (z : X) : ¬ (t = z ∧ p = z) :=
λ both, h (both.1.trans both.2.symm)

-- 归错的确切证据条件。
theorem evidence (A : X → Prop) (t : X) : ruled_out A t ↔ ¬ A t :=
⟨λ h a, h t a rfl, λ h z a e, h (e.symm ▸ a)⟩

-- 同样的不符合可有两套互换的纠错方案，双方都不能被现有证据裁掉。
theorem undecided (A : X → Prop) (t p : X) (h : t ≠ p) (ht : A t) (hp : A p) :
  (¬ ruled_out A t ∧ ¬ ruled_out A p) ∧
  (∃ z, A z ∧ z = t ∧ z ≠ p) ∧ (∃ z, A z ∧ z = p ∧ z ≠ t) :=
⟨⟨λ r, r t ht rfl, λ r, r p hp rfl⟩,
  ⟨t,ht,rfl,h⟩, ⟨p,hp,rfl,λ e,h e.symm⟩⟩

-- 若参照只能是两种报告之一，且报告不同，则在每一情形内恰好一方对。
theorem restricted (t p z : X) (h : t ≠ p) (a : z = t ∨ z = p) :
  (t = z ∧ p ≠ z) ∨ (p = z ∧ t ≠ z) :=
begin
  cases a with e e,
  { subst z, exact or.inl ⟨rfl,λ u,h u.symm⟩ },
  { subst z, exact or.inr ⟨rfl,h⟩ }
end

inductive report | t | p | different
open report

-- 两方相异且两方都有缺陷，与未限范围的前提相容。
theorem third : t ≠ p ∧ ∃ z, t ≠ z ∧ p ≠ z :=
begin
  refine ⟨_,different,_,_⟩, all_goals { intro h, cases h }
end

end LL3M11

/-
LL3-M12 | 消除冲突是否只要删去内容
局部 415
边界 417
对读 313 413 627 1663
复查 -
论题 §48 末讽刺以牺牲一切内容取得无矛盾。怎样区分没有冲突、保留原依据、仍回答原问题三个要求？
解释 同一待评问题有两路记录，两个布尔位分别标正、反两向是否有支持。记录冲突不在 Lean 的命题层同时假定 P 与非 P。保留依据要求原先为真的位仍真，保留问题只要求原先有记录时至少留下一位。
结论 双向支持给定时，保留全部原依据与输出一致不能兼得。若选择函数还须在调换正反名称后相应调换输出，则对完全对称的冲突，任何一致的选择都只能输出两位空白。若一定要答，就得另加破坏对称性的规则。
见证 清空一切保证无冲突却不再回答。优先保留肯定回答保住了问题，却不尊重正反对称。四个例子同时冲突也允许有第五个没有冲突。
译读 Aufopferung 读“牺牲”。支持、命题为真、原作者认作内在的矛盾是三件事。
留白 有限记录不能充当黑格尔矛盾学说的语义。五例仅测试以列举代替普遍根据的读法，原段没有明说这就是他的推理。也没有证明所有消解方案都必须删去内容。
-/
namespace LL3M12

def record := bool × bool
def clear (r : record) := ¬ (r.1 = tt ∧ r.2 = tt)
def live (r : record) := r.1 = tt ∨ r.2 = tt
def keep (r s : record) := (r.1 = tt → s.1 = tt) ∧ (r.2 = tt → s.2 = tt)
def rev (r : record) : record := (r.2,r.1)
def both : record := (tt,tt)
def blank : record := (ff,ff)

-- 若对同一问题两向都保留，冲突仍在。
theorem no_lossless_clear (s : record) (h : keep both s) : ¬ clear s :=
λ free, free ⟨h.1 rfl,h.2 rfl⟩

-- 清空动作无冲突，同时消除了问题的所有可用回答。
theorem cost : clear blank ∧ ¬ live blank :=
begin
  split,
  { intro h, cases h.1 },
  { intro h, cases h with h h, { cases h }, { cases h } }
end

-- 完全对称的输入在等变规则下必得对称的输出。一致性迫使其为空。
theorem equivariance_cost (resolve : record → record)
  (equiv : ∀ r, resolve (rev r) = rev (resolve r))
  (safe : clear (resolve both)) : resolve both = blank :=
begin
  have e : resolve both = rev (resolve both) := equiv both,
  generalize h : resolve both = z,
  rw h at e safe,
  cases z with a b, cases a, all_goals { cases b },
  { exact rfl },
  { cases e },
  { cases e },
  { exact false.elim (safe ⟨rfl,rfl⟩) }
end

def prefer : record → record
| (tt,b) := (tt,ff)
| (ff,b) := (ff,b)

-- 打破正反对称可以同时保持有答和一致，但改变了保留要求。
theorem priority :
  (∀ r, clear (prefer r) ∧ (live r → live (prefer r))) ∧
  ¬ (∀ r, prefer (rev r) = rev (prefer r)) :=
begin
  split,
  { intro r, cases r with a b, cases a,
    { exact ⟨λ h, bool.no_confusion h.1, λ h,h⟩ },
    { exact ⟨λ h, bool.no_confusion h.2, λ _,or.inl rfl⟩ } },
  { intro h, have e := h both, cases e }
end

-- 四个样本都冲突，余项可无冲突。这里没有声称作者以四例作归纳。
theorem beyond_four :
  ∃ t : ℕ → record, (∀ i, i < 4 → ¬ clear (t i)) ∧ clear (t 4) ∧ live (t 4) :=
begin
  refine ⟨λ i, if i < 4 then both else (tt,ff),_,_,_⟩,
  { intros i h, rw if_pos h, exact λ free,free ⟨rfl,rfl⟩ },
  { rw if_neg (nat.lt_irrefl 4), intro h, cases h.2 },
  { rw if_neg (nat.lt_irrefl 4), exact or.inl rfl }
end

end LL3M12

/-
LL3-M13 | 每项都会改善，是否有一刻全部完成
局部 -
边界 481
对读 491 1621 1629
复查 -
论题 §60 批评用无限进展把尚未统一的两方不断推到将来。把进步理解得很强，每项要求都会在有限时刻达到且以后不失，是否足以取得整体实现？
解释 时间 t 和要求 q 取自然数。满足关系取 q 不大于 t。这个次序只表示积累，未把善本身量化。另检验一条能保证达成的充分条件，给未完成阶段一个严格下降的自然数余量。
结论 每一固定要求都有稳定实现的时刻，每个时刻又都有一项仍缺。若要求有公共上界，此例在界点即可全部实现。一般地，若达成可判且每个未完成步骤都严格减少自然数余量，则在初始余量给出的步数内必有完成时刻。
见证 第 t 步满足旧要求而第 t 加 1 项仍未满足，下一步恰好补上该项。把模型限于前 B 项时，B 这一界限可以取到且不能普遍降低。
译读 sollen 是应当，Progreß 译进展。可以不断推进与在某一将来时刻确已完成有不同的量词次序。
留白 并未假定善由可数个独立任务拼成，也未从无穷进展推出任何实现都不可能。若将来已经明确承诺同一时刻的整体实现，反例不针对该承诺。
-/
namespace LL3M13

def meets (t q : ℕ) := q ≤ t

-- 每个要求都最终稳定满足。
theorem each_stabilizes : ∀ q, ∃ t, ∀ s, t ≤ s → meets s q :=
λ q, ⟨q, λ s h,h⟩

-- 任何时刻都有一项现在没有而下一步正好补上的要求。
theorem strict_progress (t : ℕ) :
  (∀ q, meets t q → meets (t+1) q) ∧ (∃ q, ¬ meets t q ∧ meets (t+1) q) :=
⟨λ q h,nat.le_trans h (nat.le_succ t), ⟨t+1,nat.lt_irrefl t,nat.le_refl _⟩⟩

-- 因而不存在同时满足一切要求的时刻。
theorem no_all : ¬ (∃ t, ∀ q, meets t q) :=
begin
  intro h, cases h with t ht, exact nat.lt_irrefl t (ht (t+1))
end

-- 对有界的一组要求，完成时刻与该界精确对应。
theorem bounded (t b : ℕ) : (∀ q, q ≤ b → meets t q) ↔ b ≤ t :=
⟨λ h, h b (nat.le_refl b), λ k q h,nat.le_trans h k⟩

-- 另加良基的剩余尺度便有明确最迟界，允许中间一口气消去多项。
theorem deadline (done : ℕ → Prop) (test : ∀ n, decidable (done n))
  (left : ℕ → ℕ) (step : ∀ n, ¬ done n → left (n+1) < left n)
  (b : ℕ) : ∀ t, left t ≤ b → ∃ k, k ≤ b ∧ done (t+k) :=
begin
  induction b with b ih,
  { intros t bound, cases test t with no yes,
    { exact false.elim (nat.not_lt_zero _ (nat.lt_of_lt_of_le (step t no) bound)) },
    { exact ⟨0,nat.le_refl _,yes⟩ } },
  { intros t bound, cases test t with no yes,
    { have h := nat.le_of_lt_succ (nat.lt_of_lt_of_le (step t no) bound),
      cases ih (t+1) h with k hk,
      refine ⟨k+1,nat.succ_le_succ hk.1,_⟩,
      rw [nat.add_comm k 1, ← nat.add_assoc], exact hk.2 },
    { exact ⟨0,nat.zero_le _,yes⟩ } }
end

-- 不存在在这个反例的每一个未完成点都可作严格递降证明的自然数余量。
theorem no_rank : ¬ (∃ left : ℕ → ℕ, ∀ t, (¬ ∀ q, meets t q) → left (t+1) < left t) :=
begin
  intro h, cases h with r step,
  have never : ∀ t, ¬ (∀ q, meets t q) := λ t u, no_all ⟨t,u⟩,
  cases deadline (λ t, ∀ q, meets t q) (λ t,is_false (never t))
    r step (r 0) 0 (nat.le_refl _) with k hk,
  exact never _ hk.2
end

end LL3M13

/-
LL3-M14 | 删去导言与从未受过影响
局部 -
边界 487
对读 489 493 41
复查 -
论题 §60 以删去篇首仍有相同经验内容来说明对科学处理方式的影响。删去已写成的开头和追问写作如何形成，要固定的条件不同。
解释 令 make 表示有无某种先前背景时形成的正文，readout 表示给定正文、有无开头时读出的内容。即使对每份固定正文开头都可删，历史比较还要容许正文随背景改变。为让两种比较尽可能接近，暂让同一开关控制背景和开头。
结论 若固定每份正文时都可删，则连正文生成过程一起改变仍同果，恰要求在无开头读法下两份可能正文同果。若该读法能区分所有不同正文，则还要求正文相同。
见证 一个读者只看正文，删不删开头都无影响。正文却可随先前背景改变，故改变生成条件可以改变结果。也有两份不同正文给出相同结果而程序有别的例子。
译读 weggelassen 取“略去”，Einfluß 单列作“影响”。两个干预的区分来自本次重构。
留白 变量之间的关系均是设定，绝无有关具体学者、作品或传播链的因果资料。作者所说的正文是否实际独立仍须文献考察。
-/
namespace LL3M14

variables {B Q : Type}
def removable (run : bool → B → Q) := ∀ b, run tt b = run ff b

-- 固定正文消去导言以后，历史比较还剩一个没有被消去的条件。
theorem remaining (make : bool → B) (run : bool → B → Q) (h : removable run) :
  (run tt (make tt) = run ff (make ff)) ↔ (run ff (make tt) = run ff (make ff)) :=
begin
  rw h (make tt)
end

-- 若空导言的读法辨得所有正文，剩下的条件等价于正文相同。
theorem discriminating (make : bool → B) (run : bool → B → Q)
  (h : removable run) (faithful : function.injective (run ff)) :
  (run tt (make tt) = run ff (make ff)) ↔ make tt = make ff :=
(remaining make run h).trans ⟨λ eq,faithful eq,congr_arg (run ff)⟩

-- 开头从不被读取，生成的正文仍可随背景变化。
theorem mediated_difference :
  ∃ (make : bool → bool) (run : bool → bool → bool),
  removable run ∧ run tt (make tt) ≠ run ff (make ff) :=
begin
  refine ⟨id,λ _ b,b,λ _,rfl,_⟩, intro h, cases h
end

-- 经验结论和处理程序分别存在正文第一、第二坐标。结果同而程序异。
theorem same_result_different_method :
  ∃ (make : bool → bool × bool) (run : bool → bool × bool → bool),
  removable run ∧ run tt (make tt) = run ff (make ff) ∧ (make tt).2 ≠ (make ff).2 :=
begin
  refine ⟨λ b,(tt,b),λ _ x,x.1,λ _,rfl,rfl,_⟩, intro h, cases h
end

end LL3M14

/-
LL3-M15 | 只顺着有条件者追索
局部 505
边界 -
对读 35 593 1125
复查 -
论题 §62 转述一条受限的解释路线，每个找出的条件仍是有条件者。作者承认沿这样的路不能找到无限者。这个限定能走多远？
解释 R x y 是从某项走到它的一个条件。允许分支、回到旧点，以及任意长但有限的解释链。F 指仍在受限范围内。U 标记要找的范围外者。只假定当前范围内的每一步仍留在其中。
结论 从 F 内开始的有限追索不会到达与 F 不相交的 U。反过来，若这种追索从来达不到 U，一定可取一个有限步封闭、包含起点又避开 U 的范围。这个反向只给形式上的隔开条件。
见证 自然数各点逐次后移，另有一个目标点。每个链上点都有后继，每个有限序号都能达到。目标点本身存在却不可达。
译读 bedingte Bedingungen 取“仍有条件的条件”。沿所给方式的中介与一切可能的中介须分开。
留白 不以域外目标指代某个已证存在的无限实体。未讨论极限步、辩证转换或雅可比原著的全部理由。
-/
namespace LL3M15

variables {X : Type}
inductive reach (R : X → X → Prop) (x : X) : X → Prop
| start : reach x
| next {y z} : reach y → R y z → reach z

-- 不封顶的有限链上保持受限性。
theorem stays (R : X → X → Prop) (F : X → Prop) (x : X)
  (h : F x) (closed : ∀ y z, F y → R y z → F z) :
  ∀ y, reach R x y → F y :=
begin
  intros y p, induction p with u v previous step ih,
  { exact h }, { exact closed _ _ ih step }
end

-- 存在封闭的隔离范围，恰好刻画从起点无法在有限步到达目标。
theorem barrier (R : X → X → Prop) (x : X) (U : X → Prop) :
  (∀ y, reach R x y → ¬ U y) ↔
  ∃ F : X → Prop, F x ∧ (∀ y z, F y → R y z → F z) ∧ (∀ y, F y → ¬ U y) :=
begin
  split,
  { intro avoid, exact ⟨reach R x,reach.start,λ y z r e,reach.next r e,avoid⟩ },
  { intro h, cases h with F ok,
    exact λ y path, ok.2.2 y (stays R F x ok.1 ok.2.1 y path) }
end

inductive point | atN : ℕ → point | goal : point
open point
inductive step : point → point → Prop
| forward (n : ℕ) : step (atN n) (atN (n+1))
def limited (x : point) := ∃ n, x = atN n

-- 序号任意，每点仍能追问，额外目标却不能从链首到达。
theorem endless_but_local :
  (∀ n, reach step (atN 0) (atN n)) ∧
  (∀ y, reach step (atN 0) y → ∃ z, step y z) ∧
  (∃ x, x = goal ∧ ¬ reach step (atN 0) x) :=
begin
  have stays_in : ∀ y, reach step (atN 0) y → limited y,
  { apply stays, { exact ⟨0,rfl⟩ },
    { intros y z hy e, cases e with n, exact ⟨n+1,rfl⟩ } },
  refine ⟨_,_,⟨goal,rfl,_⟩⟩,
  { intro n, induction n with n ih,
    { exact reach.start }, { exact reach.next ih (step.forward n) } },
  { intros y p, cases stays_in y p with n hn, rw hn, exact ⟨_,step.forward n⟩ },
  { intro path, cases stays_in goal path with n eqn, cases eqn }
end

end LL3M15

/-
LL3-M16 | 信、知道自己相信、知道所信为真
局部 511
边界 -
对读 505 525 605
复查 -
论题 §63 一方面质疑把信既排除在知识之外又称为直接知识，另一方面追问所信者在意识中以何种方式被知道。两个问题的逻辑条件不同。
解释 第一层给信 B、知识 K、直接知识 I 同一论域，明确 I 蕴涵 K。第二层另作关系语义试验。R 给出认知上尚须考虑的情形，S 给出信受者所采纳的情形。知道自己相信 p 要求沿 R 再沿 S 所到之处均有 p。
结论 在第一层有信的实例，才会令两项全称规定冲突。第二层对任意 p 从知道自己相信 p 到知道 p 的推式，恰要求每个一步 R 情形也能以 R 后接 S 到达。
见证 两个情形中 R 对当前情形自反，S 从每处只到另一指定情形。所有路径都有终点。可以知道自己的信念而该命题在当前情形仍为假。
译读 davon weiß 与 weiß, dass es wahr ist 在本研究中分别对应知道有此信受与知道内容为真，后一个说法是本次释义。
留白 关系语义来自现代重构。能区分两个命题不等于黑格尔实际作出了这个推理，也没有把宗教信仰化约为接受一组可能情形。
-/
namespace LL3M16

variables {X : Type}

-- 同一义项下，既归入知识又同知识相排斥的信只能无实例。
theorem empty_belief (B I K : X → Prop) (immediate : ∀ x, I x → K x) :
  ((∀ x, B x → I x) ∧ (∀ x, B x → ¬ K x)) ↔ (∀ x, ¬ B x) :=
begin
  split,
  { exact λ h x b, h.2 x b (immediate x (h.1 x b)) },
  { exact λ h, ⟨λ x b,false.elim (h x b),λ x b,false.elim (h x b)⟩ }
end

def holds (R : X → X → Prop) (P : X → Prop) (w : X) := ∀ v, R w v → P v
def twice (R S : X → X → Prop) (w v : X) := ∃ u, R w u ∧ S u v

-- 两层要求等价于检查所有复合路径的终点。
theorem flatten (R S : X → X → Prop) (P : X → Prop) (w : X) :
  holds R (holds S P) w ↔ holds (twice R S) P w :=
begin
  split,
  { intros h v path, cases path with u e, exact h u e.1 v e.2 },
  { exact λ h u a v b, h v ⟨u,a,b⟩ }
end

-- 必要方向用全部二步可达者作检验命题。无须先假定信念为真。
theorem bridge (R S : X → X → Prop) (w : X) :
  (∀ P, holds R (holds S P) w → holds R P w) ↔ ∀ v, R w v → twice R S w v :=
begin
  split,
  { exact λ h, h (twice R S w) (λ u r v s,⟨u,r,s⟩) },
  { exact λ paths P h v e,(flatten R S P w).mp h v (paths v e) }
end

def here (w v : bool) := v = w
def accept (_ v : bool) := v = tt
def issue (v : bool) := v = tt

-- 认知关系自反、信受关系处处有后继。两层认识仍可同内容为假并存。
theorem wrong_content :
  (∀ v, here v v) ∧ (∀ v, ∃ u, accept v u) ∧
  holds here (holds accept issue) ff ∧ ¬ holds here issue ff ∧ ¬ issue ff :=
begin
  have n : ¬ issue ff := by intro h; cases h,
  exact ⟨λ _,rfl,λ _,⟨tt,rfl⟩,λ u _ v s,s,λ k,n (k ff rfl),n⟩
end

end LL3M16

/-
LL3-M17 | 当下直接呈现与形成有中介
局部 525 537
边界 -
对读 21 533 1093
复查 531
论题 §65 拒绝把直接知识说成必然排斥中介，§66 举熟练为例，§67 又把意识的形成追溯到教育。此刻不重演过程和从来没有过程能否分开？
解释 假定有一种能力，时刻零尚未形成可直接调取的熟练。每一时步要么有形成事件 E，要么保有先前成果且保存条件 K 成立，下一时刻才可用。当前直接只要求当下可用且无需当下的训练，绝不先定义成没有历史。
结论 对任意时刻，可用恰当且仅当此前有一次形成且随后到当前为止未中断保存。即使当下直接，也须有过去事件。另就逻辑关系证明，排除孤立的中介并不排除直接与中介兼有的情形。
见证 只在第零步训练，一直保持，到第二步可直接调取。改为不保持，同一次训练到第二步不再够用。
译读 unmittelbar 指呈现方式，Vermittlung 此处先取形成史。Erziehung、Entwicklung、Bildung 在例中合并为形成事件，三者在原书中并非同义。
留白 初始无现成能力、形成与保存的时序是追加条件。推演没有验证教育必需性的经验全称判断，从形成史也不能直接推出逻辑的内在中介。
-/
namespace LL3M17

def ready (E K : ℕ → Prop) : ℕ → Prop
| 0 := false
| (n+1) := E n ∨ (ready n ∧ K n)

def history (E K : ℕ → Prop) (n : ℕ) :=
  ∃ i, i < n ∧ E i ∧ ∀ j, i < j → j < n → K j

-- 用最后一段未中断的保存区间刻画当前可用状态。事件不要求唯一。
theorem criterion (E K : ℕ → Prop) (n : ℕ) :
  ready E K n ↔ history E K n :=
begin
  induction n with n ih,
  { split, { intro h, exact false.elim h },
    { intro h, cases h with i hi, exact nat.not_lt_zero i hi.1 } },
  { split,
    { intro h, cases h with new kept,
      { refine ⟨n,nat.lt_succ_self _,new,_⟩,
        intros j a b,
        exact false.elim (nat.lt_irrefl n (nat.lt_of_lt_of_le a (nat.le_of_lt_succ b))) },
      { cases ih.mp kept.1 with i hi,
        refine ⟨i,nat.lt_trans hi.1 (nat.lt_succ_self _),hi.2.1,_⟩,
        intros j a b, cases nat.eq_or_lt_of_le (nat.le_of_lt_succ b) with eq lt,
        { rw eq, exact kept.2 },
        { exact hi.2.2 j a lt } } },
    { intro h, cases h with i hi,
      cases nat.eq_or_lt_of_le (nat.le_of_lt_succ hi.1) with eq lt,
      { subst i, exact or.inl hi.2.1 },
      { exact or.inr ⟨ih.mpr ⟨i,lt,hi.2.1,λ j a b,
          hi.2.2 j a (nat.lt_trans b (nat.lt_succ_self _))⟩,
          hi.2.2 n lt (nat.lt_succ_self _)⟩ } } }
end

def direct (E K : ℕ → Prop) (t : ℕ) := ready E K t ∧ ¬ E t

-- 当前不训练与历史中必有训练可以并存。
theorem formed (E K : ℕ → Prop) (t : ℕ) (d : direct E K t) :
  (¬ E t) ∧ ∃ i, i < t ∧ E i :=
begin
  cases (criterion E K t).mp d.1 with i hi, exact ⟨d.2,i,hi.1,hi.2.1⟩
end

def once (i : ℕ) := i = 0

-- 同一个过去事件，有无保存导致不同的结果。
theorem retention :
  direct once (λ _,true) 2 ∧ ¬ ready once (λ _,false) 2 :=
begin
  refine ⟨⟨or.inr ⟨or.inl rfl,trivial⟩,_⟩,_⟩,
  { intro h, cases h },
  { intro h, cases h with h h, { cases h }, { exact h.2 } }
end

-- 让步到孤立中介完全不足，也未排除直接与中介共同支持真内容。
theorem mixed_case :
  ∃ I M T : bool → Prop, (∀ x, M x → ¬ I x → ¬ T x) ∧
  (∃ x, M x ∧ ¬ I x) ∧ (∃ x, T x ∧ I x ∧ M x) :=
begin
  refine ⟨λ x,x = tt,λ _,true,λ x,x = tt,λ x _ n,n,
    ⟨ff,trivial,_⟩,⟨tt,rfl,rfl,trivial⟩⟩,
  intro h, cases h
end

end LL3M17

/-
LL3-M18 | 逻辑的三面与逻辑学的三部
局部 -
边界 611 633
对读 617 621 627 635 637 639 641 643 645 647
复查 613
论题 §§79、83 都有三项。若接受每个逻辑实在者都有三面，可以同时说每部只允许其中一面吗？
解释 用两个不同的类型分别列出章目和环节。对研究选定的逻辑实在者，p 指其讨论位置，H 指它有哪些环节。允许表必须保留原有的环节。每部都选得到这样的实例是另列的条件，绝不把一个章名本身当作逻辑实在者。
结论 若每项具三面，保留关系的允许表恰在每个有实例的分部容许全部三面。只要有一个实例，给每部唯一指定一个可有的环节就会漏项。若三部都有实例，则九种位置和环节的配合全被要求。
见证 选每个章目各一个位置，三面齐备，非互斥表能保留全部配合。空的选样下唯一容许表通过检验，故不能省去非空条件。
译读 Seiten 为面向，Momente 为环节，Teile 为分部。“每个”的落点在 L613。§83 下两组三项是对同一章目的再说明。
留白 不排除某章着重突出某面。不能凭三个构造子证明全部逻辑必然只有三面或三部，也未证明每个例子确实实现全部环节。
-/
namespace LL3M18

inductive part | being | essence | concept_idea
inductive side | understanding | dialectical | speculative
open part side
variables {X : Type}

def keeps (p : X → part) (H : X → side → Prop) (T : part → side → Prop) :=
  ∀ x s, H x s → T (p x) s

-- 章目只管定位。对有实例的分部，保持全部环节强制容许整行。
theorem rows (p : X → part) (H : X → side → Prop) (all : ∀ x s, H x s)
  (T : part → side → Prop) :
  keeps p H T ↔ ∀ b, (∃ x, p x = b) → ∀ s, T b s :=
begin
  split,
  { intros k b found s, cases found with x h, rw ← h, exact k x s (all x s) },
  { exact λ h x s _, h (p x) ⟨x,rfl⟩ s }
end

-- 每部有例时，九种组合都必须允许。
theorem full (p : X → part) (occupied : ∀ b, ∃ x, p x = b)
  (H : X → side → Prop) (all : ∀ x s, H x s)
  (T : part → side → Prop) (k : keeps p H T) :
  ∀ b s, T b s :=
λ b,(rows p H all T).mp k b (occupied b)

-- 有一个例就不能把“只允许的环节”做成以分部为自变量的函数。
theorem no_diagonal (p : X → part) (H : X → side → Prop)
  (all : ∀ x s, H x s) (x : X) (f : part → side) :
  ¬ keeps p H (λ b s, f b = s) :=
begin
  intro k,
  have a : f (p x) = understanding := k x understanding (all _ _),
  have b : f (p x) = dialectical := k x dialectical (all _ _),
  have clash := a.symm.trans b, cases clash
end

-- 分科和全体环节并存的一个非空解释。
theorem compatible :
  (∀ b : part, ∃ x : part, id x = b) ∧
  keeps id (λ (_ : part) _,true) (λ _ _,true) :=
⟨λ b,⟨b,rfl⟩,λ _ _ _,trivial⟩

-- 只要样本全空，任意表都通过保留检验。
theorem empty_sample (p : empty → part) (H : empty → side → Prop)
  (T : part → side → Prop) : keeps p H T :=
by intro x; cases x

end LL3M18

/-
LL3-M19 | 保留对立的两端，是否也保留过渡方向
局部 -
边界 621 627
对读 617 623 629 1165 1655 1663
复查 -
论题 §§80–82 区别固定规定、向对立面的过渡和在对立中把握统一。只让结果记住参与的两端，已能看出从哪里转到哪里吗？
解释 准许的转变由 R 指定。结果只做一项最少的保留，给定一个规定，可以查它是否为这次转变的一端。可辨认方向指任意两条准许的转变若所有查询都同答，则起点和终点各自相同。
结论 保留两端的结果能辨出方向，当且仅当没有两个不同规定间的往返都获准。证明容许自环。若另记原来的起点，则不再需要禁止往返。
见证 取两个相异规定，两种方向均准许。两端的记录完全相同，却不能从结果恢复起点。加上起点这一项能消除歧义。
译读 das Affirmative 先理解为保留下来的肯定内容。两端是否可查仅是一个保留下限，绝不等同于肯定结果本身。
留白 R 给定并未显示规定何以自身扬弃。如果两端发生质变，原项是否还应按同一名称可查也须论证。
-/
namespace LL3M19

variables {X : Type}
def member (a b z : X) := z = a ∨ z = b
def same (a b c d : X) := ∀ z, member a b z ↔ member c d z
def oriented (R : X → X → Prop) :=
  ∀ a b c d, R a b → R c d → same a b c d → a = c ∧ b = d

-- 交换始末对单纯成员问题不可见。
theorem reversal (a b : X) : same a b b a :=
λ z, ⟨λ h,or.elim h or.inr or.inl, λ h,or.elim h or.inr or.inl⟩

-- 若再保存起点，另一端可以唯一识别，包含自环情形。
theorem add_origin (a b c d : X) (h : same a b c d) (e : a = c) : b = d :=
begin
  subst c,
  cases (h b).mp (or.inr rfl) with ba bd,
  { cases (h d).mpr (or.inr rfl) with da db,
    { exact ba.trans da.symm }, { exact db.symm } },
  { exact bd }
end

-- 全部成员查询相同，仅有同向与反向两种可能。
theorem endpoints (a b c d : X) (h : same a b c d) :
  (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
begin
  cases (h a).mp (or.inl rfl) with ac ad,
  { exact or.inl ⟨ac,add_origin a b c d h ac⟩ },
  { have s : same a b d c := λ z, (h z).trans (reversal c d z),
    exact or.inr ⟨ad,add_origin a b d c s ad⟩ }
end

-- 成员记录足以比对方向的精确条件是关系反对称。
theorem orientation (R : X → X → Prop) :
  oriented R ↔ ∀ a b, R a b → R b a → a = b :=
begin
  split,
  { exact λ h a b u v, (h a b b a u v (reversal a b)).1 },
  { intros anti a b c d u v h,
    cases endpoints a b c d h with e e, { exact e },
    { cases e with ad bc, subst d, subst c,
      exact ⟨anti _ _ u v,anti _ _ v u⟩ } }
end

-- 两个相异规定都能走回对方时，端点保存不足以还原过程。
theorem two_way : ¬ oriented (λ a b : bool, a ≠ b) :=
begin
  have no : (ff : bool) ≠ tt := by intro h; cases h,
  exact λ h,no ((orientation _).mp h ff tt no (λ e,no e.symm))
end

end LL3M19

/-
LL3-M20 | 抽去限制、共有规定和全体规定
局部 -
边界 671
对读 387 667 669 675 677
复查 -
论题 §86 从最贫乏的定义说到每一实在中的实在者。若把抽去各自限制试读为取共同规定，这如何区别于把分布在各处的每一规定都赋给一个对象？
解释 X 是给定诸例，F 是可检验的规定，R x p 表示 x 具备 p。共同项要求每例均有，汇集项只要求有例。另问有无单一例兼具全部汇集项。没有把被定义的绝对者预设为 X 的元素。
结论 取共同规定是满足保留每例的最强条件，再取满足者不改变原有共同规定。给定非空例域，共同与汇集逐项等价恰好要求各例不可由任何给定规定区分。汇集全有一个见证又是另一问题。
见证 三例各缺三项中的一项。任意两项可兼得，三项各有见证，但没有共同项，也没有一例兼备。另一例可兼备而仍有非共同项。
译读 Inbegriff 暂译“总括”，das Reale in aller Realität 暂译“一切实在性中的实在者”。词面不规定现代集合运算。
留白 两种操作都是对照。哪些规定才是限制、何以抽去限制后有纯存在，并未由谓词表给定。没有从并置的表述推出爱利亚学派、雅可比或斯宾诺莎之间的传承。
-/
namespace LL3M20

variables {X F : Type}

def core_of (R : X → F → Prop) (S : X → Prop) (p : F) := ∀ x, S x → R x p
def extent (R : X → F → Prop) (T : F → Prop) (x : X) := ∀ p, T p → R x p
def pooled (R : X → F → Prop) (p : F) := ∃ x, R x p

-- 在所有原例上成立的每一个规定恰为可以收入共同项的规定。
theorem strongest (R : X → F → Prop) (S : X → Prop) (T : F → Prop) :
  (∀ x, S x → extent R T x) ↔ (∀ p, T p → core_of R S p) :=
⟨λ h p hp x hx, h x hx p hp, λ h x hx p hp, h p hp x hx⟩

-- 由共同项重新挑例，可以增加例，但再取共同项恰好回到原有诸项。
theorem closed_core (R : X → F → Prop) (S : X → Prop) (p : F) :
  core_of R (extent R (core_of R S)) p ↔ core_of R S p :=
⟨λ h x hx, h x (λ q hq, hq x hx), λ h x hx, hx p h⟩

-- 只要有一个实例，两种操作重合与给定语言不能区分任何两例等价。
theorem collapse (R : X → F → Prop) (w : X) :
  (∀ p, core_of R (λ _,true) p ↔ pooled R p) ↔
  (∀ x y p, R x p → R y p) :=
begin
  split,
  { exact λ h x y p hx,(h p).mpr ⟨x,hx⟩ y trivial },
  { intros h p, split, { exact λ k,⟨w,k w trivial⟩ },
    { intros k y _, cases k with x hx, exact h x y p hx } }
end

inductive item | a | b | c
open item
def has (x p : item) := x ≠ p

-- 三种规定任取两项，都有一个对象同时具备。
theorem any_pair (p q : item) : ∃ x, has x p ∧ has x q :=
begin
  cases p; cases q,
  { exact ⟨b,by intro h; cases h,by intro h; cases h⟩ },
  { exact ⟨c,by intro h; cases h,by intro h; cases h⟩ },
  { exact ⟨b,by intro h; cases h,by intro h; cases h⟩ },
  { exact ⟨c,by intro h; cases h,by intro h; cases h⟩ },
  { exact ⟨a,by intro h; cases h,by intro h; cases h⟩ },
  { exact ⟨a,by intro h; cases h,by intro h; cases h⟩ },
  { exact ⟨b,by intro h; cases h,by intro h; cases h⟩ },
  { exact ⟨a,by intro h; cases h,by intro h; cases h⟩ },
  { exact ⟨a,by intro h; cases h,by intro h; cases h⟩ }
end

-- 每项都有见证，却无共同规定，又无兼具汇集项的单一例。
theorem three_fail :
  (∀ p, pooled has p ∧ ¬ core_of has (λ _,true) p) ∧
  ¬ (∃ x, extent has (pooled has) x) :=
begin
  have all : ∀ p, pooled has p,
  { intro p, cases any_pair p p with x h, exact ⟨x,h.1⟩ },
  refine ⟨λ p,⟨all p,λ c,c p trivial rfl⟩,_⟩,
  intro k, cases k with x g, exact g x (all x) rfl
end

-- 单一兼备者本身不能保证每例都具备相同规定。
theorem greatest_without_collapse :
  ∃ R : bool → bool → Prop, (∃ x, extent R (pooled R) x) ∧
    ∃ p, pooled R p ∧ ¬ core_of R (λ _,true) p :=
begin
  refine ⟨λ x p,x = tt ∨ p = ff, ⟨tt,λ p _, or.inl rfl⟩,
    tt,⟨tt,or.inl rfl⟩,_⟩,
  intro h, cases h ff trivial with k k; cases k
end

end LL3M20

/-
LL3-M21 | 否定一项何时给得出一个他项
局部 -
边界 707
对读 703 711 715 723
复查 -
论题 §§90–91 要把抽象的无和作为某物的他在区分开。试问只给“这不是 p”，需要怎样的分类前提，才可换成“它确有一个不同的规定”？
解释 固定同一方面。R x p 表示 x 有规定 p。用带有证人的“另有一项 q 与 p 不同”测试他在读法。若至少给定一项可对每个 x 判定的规定 w，可严格刻画两句互换的代价。
结论 从否定到带见证的他项，恰需每个 x 在域内有项。从他项到否定，恰需同一方面两项至多双重否定地相同。规定相等可判时即单值。可判条件下，互换恰要求穷尽且不重叠。
见证 有未分类者时，一项都没有也能否定 p。可兼有两项时，虽有他项却仍有 p。即使分类完备，从否定 p 也不一定能为所有对象指定同一个 q。
译读 Anderssein 取“他在”，先保留相对哪一项、另有哪一项。这里用某物的另一规定考察一个受限读法。
留白 原文并未把定在定义为分类函数。性质的内在否定、某物同他物发生的关系与变化性都没有化约为互斥标签。两项能否归到同一比较方面须另证。
-/
namespace LL3M21

variables {X F : Type}
def another (R : X → F → Prop) (x : X) (p : F) := ∃ q, R x q ∧ q ≠ p

-- 只须一个可判定的参照项，就可由各否定都给出他项，恢复分类的穷尽性。
theorem coverage (R : X → F → Prop) (w : F) (check : ∀ x, decidable (R x w)) :
  (∀ x p, ¬ R x p → another R x p) ↔ (∀ x, ∃ p, R x p) :=
begin
  split,
  { intros h x, cases check x with no yes,
    { cases h x w no with q hq, exact ⟨q,hq.1⟩ },
    { exact ⟨w,yes⟩ } },
  { intros all x p neg, cases all x with q hq,
    exact ⟨q,hq,λ e,neg (e ▸ hq)⟩ }
end

-- 从有他项反推原项不成立的精确条件，不先假定规定的相等可判。
theorem exclusion (R : X → F → Prop) :
  (∀ x p, another R x p → ¬ R x p) ↔
  (∀ x p q, R x p → R x q → ¬ ¬ (p = q)) :=
begin
  split,
  { exact λ h x p q hp hq ne, h x q ⟨p,hp,ne⟩ hq },
  { intros h x p a hp, cases a with q hq, exact h x q p hq.1 hp hq.2 }
end

-- 加上相等可判，即得熟悉的恰分为一项的条件。
theorem exact_partition (R : X → F → Prop) (w : F)
  (check : ∀ x, decidable (R x w)) (eqtest : ∀ p q : F, decidable (p = q)) :
  (∀ x p, (¬ R x p) ↔ another R x p) ↔
  ((∀ x, ∃ p, R x p) ∧ (∀ x p q, R x p → R x q → p = q)) :=
begin
  split,
  { intro h, refine ⟨(coverage R w check).mp (λ x p,(h x p).mp),_⟩,
    intros x p q hp hq, cases eqtest p q with no yes,
    { exact false.elim ((exclusion R).mp (λ x p,(h x p).mpr) x p q hp hq no) },
    { exact yes } },
  { intro h, exact λ x p,⟨(coverage R w check).mpr h.1 x p,
      (exclusion R).mpr (λ y a b ha hb n,n (h.2 y a b ha hb)) x p⟩ }
end

-- 空位与重叠各自打断一个方向。
theorem two_faults :
  (∃ R : bool → bool → Prop, (¬ R ff tt) ∧ ¬ another R ff tt) ∧
  (∃ R : bool → bool → Prop, R ff tt ∧ another R ff tt) :=
begin
  refine ⟨⟨λ x p,x = tt ∧ p = tt,_,_⟩,⟨λ _ _,true,trivial,ff,trivial,_⟩⟩,
  { intro h, cases h.1 },
  { intro h, cases h with q hq, cases hq.1.1 },
  { intro h, cases h }
end

-- 完备单值分类中的否定 p 可以由不同对象以不同方式满足。
theorem no_uniform :
  ∃ f : bool → ℕ, (∀ x, f x ≠ 2) ∧ ¬ (∃ q, q ≠ 2 ∧ ∀ x, f x = q) :=
begin
  refine ⟨λ x,cond x 1 0,_,_⟩,
  { intro x, cases x; intro h; cases h },
  { intro h, cases h with q hq, have e := (hq.2 ff).trans (hq.2 tt).symm, cases e }
end
end LL3M21

/-
LL3-M22 | 数目、单位与合计的逆向识别
局部 769 771
边界 767
对读 773 775
复查 777 779
论题 §102 以数目和单位的关系区别计算样式。把数个一组成一组，再合并若干组。何时能由所得计数资料反认每个单位都相同？
解释 用只有一种元素的有限列表呈现多个一。把多组列表按顺序接合，再数其中有几个一。外层长度表示组数，内层长度表示每组的单位大小。增加一个逆问题，允许观察每合入一组后的总数。
结论 任意分组合计等于各组大小之和。每组都有 k 个一，当且仅当每个前段合计都为该段组数乘 k。若 k 又等于总组数便是平方。只看最后的乘积不足以反推等组。
见证 一和三与二和二都是两组，共四个一。前者第一步只有一，后者每步增加二。没有任何组时，逐组条件对所有 k 成立，不能识别单位。
译读 Eins 为一，Anzahl 暂取组数，Einheit 暂取被当作一组的量。等组是本模型对同一单位的操作化。
留白 这里只处理自然数有限分组，顺序由观察者附加。一般合计、等组合计和平方的适用条件逐层收紧，不能推出一切算术运算只有这三种。旧 Audit.S102 另验交换律。
-/
namespace LL3M22

abbreviation ones := list unit
abbreviation groups := list ones

def sum_sizes : groups → ℕ
| [] := 0
| (a::s) := a.length + sum_sizes s

def uniform (s : groups) (k : ℕ) := ∀ a : ones, a ∈ s → a.length = k
def observations (s : groups) (k : ℕ) :=
  ∀ p t : groups, s = p ++ t → p.join.length = p.length * k

-- 对表示若干个“一”的列表按头尾归纳，直接核对拼接的长度。
theorem glue (u v : ones) : (u ++ v).length = u.length + v.length :=
begin
  induction u with h t ih, { exact (nat.zero_add _).symm },
  change nat.succ (t ++ v).length = nat.succ t.length + v.length,
  rw [ih,nat.succ_add]
end

-- 每增加一组，在左侧增加一个单位。
theorem extra_group (a k : ℕ) : nat.succ a * k = k + a*k :=
begin
  induction k with k ih, { exact rfl },
  rw [nat.mul_succ,nat.mul_succ,ih,nat.succ_add,nat.add_succ,nat.add_assoc]
end

-- 先接合再数，与先数每组再合计相同。
theorem count (s : groups) : s.join.length = sum_sizes s :=
begin
  induction s with a t ih, { exact rfl },
  change (a ++ t.join).length = a.length + sum_sizes t,
  rw [glue,ih]
end

-- 等大组给出乘法，对任意有限组列都成立。
theorem product (s : groups) (k : ℕ) (h : uniform s k) :
  s.join.length = s.length * k :=
begin
  induction s with a t ih,
  { exact (nat.zero_mul _).symm },
  { have hs := h a (list.mem_cons_self a t),
    have ht := ih (λ x hx,h x (list.mem_cons_of_mem a hx)),
    change (a ++ t.join).length = nat.succ t.length * k,
    rw [glue,hs,ht,extra_group] }
end

-- 把各个前段的总数保留下来，才能在下述意义下反推等组。
theorem recover (s : groups) (k : ℕ) : uniform s k ↔ observations s k :=
begin
  split,
  { intros h p t e, apply product, intros x hx, subst s, apply h, clear h,
    induction p with a p ih,
    { cases hx },
    { cases list.eq_or_mem_of_mem_cons hx with eq r,
      { subst x, exact list.mem_cons_self _ _ },
      { exact list.mem_cons_of_mem _ (ih r) } } },
  { induction s with a s ih,
    { intros _ x hx, cases hx },
    { intro o,
      have first : a.length = k,
      { have e := o [a] s rfl,
        change (a ++ []).length = 1 * k at e,
        rw [glue,show 1 * k = k + 0 * k,from extra_group 0 k,nat.zero_mul] at e, exact e },
      have tail : observations s k,
      { intros p t e,
        have e' := o (a::p) t (congr_arg (list.cons a) e),
        change (a ++ p.join).length = nat.succ p.length * k at e',
        rw [glue,first,extra_group] at e',
        have strip : ∀ a b c : ℕ, a+b = a+c → b = c,
        { intros a b c v, induction a with a ih, { rw [nat.zero_add,nat.zero_add] at v, exact v },
          rw [nat.succ_add,nat.succ_add] at v, exact ih (nat.succ.inj v) },
        exact strip _ _ _ e' },
      intros x hx, cases list.eq_or_mem_of_mem_cons hx with eq rest,
      { exact eq.symm ▸ first },
      { exact ih tail x rest } } }
end

-- 单位和数目相等是等组情形的进一步限制。
theorem square (s : groups) (h : uniform s s.length) :
  s.join.length = s.length * s.length := product _ _ h

def uneven : groups := [[()],[(),(),()]]
def evenrows : groups := [[(),()],[(),()]]

-- 两列的组数和合计都相同，只有一列逐步符合单位二。
theorem same_total :
  uneven.length = evenrows.length ∧ uneven.join.length = evenrows.join.length ∧
  uneven.join.length = uneven.length * 2 ∧ ¬ observations uneven 2 ∧
  observations evenrows 2 :=
begin
  refine ⟨rfl,rfl,rfl,_,(recover _ _).mp _⟩,
  { intro h, have e := h [[()]] [[(),(),()]] rfl, cases e },
  { intros x hx,
    cases list.eq_or_mem_of_mem_cons hx with a b, { subst x, exact rfl },
    cases list.eq_or_mem_of_mem_cons b with c d, { subst x, exact rfl }, cases d }
end

-- 非空组列中的单位可由观察唯一识别。
theorem unique_size {s : groups} {a : ones} (ha : a ∈ s) {m n : ℕ}
  (hm : observations s m) (hn : observations s n) : m = n :=
(((recover _ _).mpr hm) a ha).symm.trans (((recover _ _).mpr hn) a ha)

-- 空组列没有这样的可辨识性。
theorem empty (k : ℕ) : observations [] k :=
begin
  apply (recover _ _).mp, intros a ha, cases ha
end
end LL3M22

/-
LL3-M23 | 同一定量的两种呈现能否共用加法
局部 -
边界 785
对读 767 787 791
复查 -
论题 §103 将内具多样和简单的度数同指一个定量的界限。若以 n 个单位呈现外延量，以读数 g n 呈现度数，由读数能否辨别合计，又能否直接把读数相加？
解释 限于自然数。两读数可以合成为某读数，意指有相应的两个外延量，且它们的和给出该读数。只要求在实际可取的读数上合成，不强求每个自然数都有对应外延量。
结论 合成结果唯一的充要条件是相同读数在加同量后仍相同。严格递增足以保证唯一。普通加法本身总能合成，恰好要求 g n 等于 n 乘 g 1。
见证 平方严格递增，因而原量可辨，但两个读数一合成四。再把一及以上的量都记作一，仍可唯一合成而不能辨回原量。最后让零和一同读、二另读，合成失去唯一性。
译读 Grad 译“度数”以别于 Maß 的“度”。内涵量与外延量在本段涉及定量的规定性，§103 附段还区分了连续与离散。
留白 模型自行给了离散单位、外延合计和读数函数。原文没有提出所有强度可测、数值可加或特定物理合成律。
-/
namespace LL3M23

def combined (g : ℕ → ℕ) (a b c : ℕ) :=
  ∃ m n, g m = a ∧ g n = b ∧ g (m+n) = c
def unique (g : ℕ → ℕ) :=
  ∀ a b c d, combined g a b c → combined g a b d → c = d
def stable (g : ℕ → ℕ) := ∀ m n t, g m = g n → g (m+t) = g (n+t)

-- 一边的平移检验已经足够，因为外延量的加法可交换。
theorem criterion (g : ℕ → ℕ) : unique g ↔ stable g :=
begin
  split,
  { exact λ h m n t e, h (g n) (g t) _ _ ⟨m,t,e,rfl,rfl⟩ ⟨n,t,rfl,rfl,rfl⟩ },
  { intros h a b c d hc hd, cases hc with m h1, cases h1 with n h2,
    cases hd with u h3, cases h3 with v h4,
    have e := h m u n (h2.1.trans h4.1.symm),
    have f := h n v u (h2.2.1.trans h4.2.1.symm),
    rw [nat.add_comm n u,nat.add_comm v u] at f,
    exact h2.2.2.symm.trans (e.trans (f.trans h4.2.2)) }
end

-- 能保序地区分原量足够保证合成结果唯一。
theorem order_suffices (g : ℕ → ℕ) (mono : ∀ m n, m < n → g m < g n) : unique g :=
begin
  apply (criterion g).mpr, intros m n t e,
  cases @nat.le_total m n with le le,
  { cases nat.eq_or_lt_of_le le with eq lt,
    { rw eq }, { have bad := mono _ _ lt, rw e at bad, exact false.elim (nat.lt_irrefl _ bad) } },
  { cases nat.eq_or_lt_of_le le with eq lt,
    { rw eq }, { have bad := mono _ _ lt, rw e at bad, exact false.elim (nat.lt_irrefl _ bad) } }
end

-- 若要求直接对读数作普通加法，整条标度就由一单位的读数确定。
theorem additive_iff (g : ℕ → ℕ) :
  (∀ m n, g (m+n) = g m + g n) ↔ (∀ n, g n = n * g 1) :=
begin
  have dist : ∀ a b c : ℕ, (a+b)*c = a*c+b*c,
  { intros a b c, induction c with c ih, { exact rfl },
    rw [nat.mul_succ,nat.mul_succ,nat.mul_succ,ih,
      nat.add_assoc,nat.add_left_comm (b*c),← nat.add_assoc] },
  have one : ∀ a : ℕ, 1*a = a,
  { intro a, induction a with n ih, { exact rfl }, { rw [nat.mul_succ,ih] } },
  have strip : ∀ a b c : ℕ, a+b = a+c → b = c,
  { intros a b c v, induction a with a ih, { rw [nat.zero_add,nat.zero_add] at v, exact v },
    rw [nat.succ_add,nat.succ_add] at v, exact ih (nat.succ.inj v) },
  split,
  { intros h n, induction n with n ih,
    { have e : g 0 + g 0 = g 0 + 0 := (h 0 0).symm,
      exact (strip _ _ _ e).trans (nat.zero_mul _).symm },
    { change g (n+1) = (n+1)*g 1, rw [dist,one,h n 1,ih] } },
  { intros h m n, rw [h (m+n), h m, h n, dist] }
end

def sq (n : ℕ) := n * n

-- 平方标度可以辨别合计，但读数不能直接相加。
theorem square_case : unique sq ∧ combined sq 1 1 4 ∧ ¬ combined sq 1 1 2 :=
begin
  have u : unique sq,
  { apply order_suffices, intros x y h,
    have m : ∀ k, x*k ≤ y*k,
    { intro k, induction k with k ih, { exact nat.le_refl 0 },
      rw [nat.mul_succ, nat.mul_succ], exact nat.add_le_add ih (nat.le_of_lt h) },
    have p : 0 < y := nat.lt_of_le_of_lt (nat.zero_le x) h,
    have q : y*x < y*(x+1) := nat.lt_add_of_pos_right p,
    have a : ∀ k, y*(x+1) ≤ y*((x+1)+k),
    { intro k, induction k with k ih, { exact nat.le_refl _ },
      exact nat.le_trans ih (nat.le_add_right _ _) },
    cases nat.le.dest (h : x+1 ≤ y) with k e,
    have b : y*(x+1) ≤ y*y := (congr_arg (λ r, y*r) e) ▸ a k,
    exact nat.lt_of_le_of_lt (m x) (nat.lt_of_lt_of_le q b) },
  have four : combined sq 1 1 4 := ⟨1,1,rfl,rfl,rfl⟩,
  refine ⟨u,four,_⟩, intro two, have e := u _ _ _ _ four two, cases e
end

def sat : ℕ → ℕ
| 0 := 0
| (n+1) := 1

-- 可唯一合成的读数仍可能丢失原量。
theorem saturation : unique sat ∧ sat 1 = sat 2 :=
begin
  refine ⟨(criterion sat).mpr _,rfl⟩, intros m n t e,
  rw [nat.add_comm m t,nat.add_comm n t],
  cases m; cases n; try { cases e },
  all_goals { reflexivity }
end

def delayed : ℕ → ℕ
| 0 := 0
| 1 := 0
| (n+2) := 1

-- 零和一同读，加一后却不同读。
theorem ambiguous : ¬ unique delayed :=
begin
  intro h, have e := (criterion _).mp h 0 1 1 rfl, cases e
end
end LL3M23

/-
LL3-M24 | 比、等倍变换与附加的质
局部 797
边界 801
对读 785 807 811
复查 -
论题 §105 将两个直接量作为比的两端来考察，§106 仍把质和量的规定说成彼此外在。只看比值时，两端的哪些变化无关？给一个性质，怎么查它是否只依赖比值？
解释 选非负整数的有序对，第二项为正。用交叉乘积相等定义同比，另以两对各自乘上某个正整数后得到同一对来表述可通约。Q 是任给数对谓词。
结论 合法数对同比当且仅当存在共同的正整数放大结果。交叉等式的传递证明只需中间对分母为正。性质对所有同比对不变，当且仅当对每一次正整数等倍放大不变。
见证 一比二和二比四同比，首项等于一这一性质却变了。若放入零比零，它能把一比一和二比一接起来，两端并不同比。
译读 Exponent 在本节按“比值”处理，两端次序是解释所选。没有将它当成幂运算的指数。
留白 所有结论限于选定的整数比。把 Q 限定为同比不变仍没有选出哪一种质，更不足以论证进入度的必然性。任给两量未必来自本模型。
-/
namespace LL3M24

abbreviation pair := ℕ × ℕ
def valid (x : pair) := 0 < x.2
def enlarge (k : ℕ) (x : pair) : pair := (k * x.1,k * x.2)
def ratio (x y : pair) := x.1 * y.2 = y.1 * x.2
def meet (x y : pair) := ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ enlarge m x = enlarge n y

-- 倍数换位只重排相同的加法。
theorem swap (a b : ℕ) : a*b = b*a :=
begin
  have dist : ∀ a b c : ℕ, (a+b)*c = a*c+b*c,
  { intros a b c, induction c with c ih, { exact rfl },
    rw [nat.mul_succ,nat.mul_succ,nat.mul_succ,ih,
      nat.add_assoc,nat.add_left_comm (b*c),← nat.add_assoc] },
  have one : ∀ a : ℕ, 1*a = a,
  { intro a, induction a with n ih, { exact rfl }, { rw [nat.mul_succ,ih] } },
  induction b with b ih,
  { exact (nat.zero_mul a).symm },
  { change a*(b+1)=(b+1)*a, rw [dist,one,nat.mul_succ,ih] }
end

-- 两次放大可合为一次。
theorem associate (a b c : ℕ) : (a*b)*c = a*(b*c) :=
begin
  have dist : ∀ x y : ℕ, a*(x+y) = a*x+a*y,
  { intros x y, induction y with y ih, { exact rfl },
    rw [nat.add_succ,nat.mul_succ,nat.mul_succ,ih,nat.add_assoc] },
  induction c with c ih, { exact rfl },
  rw [nat.mul_succ,nat.mul_succ,dist,ih]
end

-- 正倍数放大严格保序，用来证明正性和消去。
theorem strict {a m n : ℕ} (p : 0 < a) (h : m < n) : a*m < a*n :=
begin
  have step : a*m < a*(m+1) := nat.lt_add_of_pos_right p,
  have more : ∀ k, a*(m+1) ≤ a*((m+1)+k),
  { intro k, induction k with k ih, { exact nat.le_refl _ },
    exact nat.le_trans ih (nat.le_add_right _ _) },
  cases nat.le.dest (h : m+1 ≤ n) with k e,
  have b : a*(m+1) ≤ a*n := (congr_arg (λ r,a*r) e) ▸ more k,
  exact nat.lt_of_lt_of_le step b
end

-- 中间分母非零便能消去，首尾分母在这一引理中还不必为正。
theorem trans {x y z : pair} (vy : valid y) (h : ratio x y) (k : ratio y z) :
  ratio x z :=
begin
  unfold ratio at *,
  have cancel : ∀ m n, y.2*m = y.2*n → m = n,
  { intros m n e, cases nat.lt_trichotomy m n with p q,
    { have bad := strict vy p, rw [e] at bad, exact false.elim (nat.lt_irrefl _ bad) },
    { cases q with u v, { exact u },
      { have bad := strict vy v, rw [e] at bad, exact false.elim (nat.lt_irrefl _ bad) } } },
  apply cancel,
  calc
    y.2 * (x.1 * z.2) = x.1 * y.2 * z.2 : by rw [← associate,swap y.2 x.1]
    ... = y.1 * x.2 * z.2 : by rw h
    ... = y.1 * z.2 * x.2 : by rw [associate,swap x.2 z.2,associate]
    ... = z.1 * y.2 * x.2 : by rw k
    ... = y.2 * (z.1 * x.2) : by rw [← associate,swap y.2 z.1]
end

-- 等倍放大不改交叉等式。合法性另须倍数非零。
theorem scale (x : pair) (k : ℕ) : ratio x (enlarge k x) :=
begin
  change x.1 * (k * x.2) = k * x.1 * x.2, rw [← associate,swap x.1 k]
end

-- 正整数放大把合法对仍送入合法对。
theorem valid_scale {x : pair} (v : valid x) {k : ℕ} (pos : 0 < k) :
  valid (enlarge k x) := strict pos v

-- 同比的两个表示总能被正整数倍放大到同一个表示，反之亦然。
theorem common {x y : pair} (vx : valid x) (vy : valid y) :
  ratio x y ↔ meet x y :=
begin
  split,
  { intro h, refine ⟨y.2,x.2,vy,vx,_⟩,
    unfold enlarge, unfold ratio at h,
    rw [swap y.2 x.1,h,swap y.1 x.2,swap y.2 x.2] },
  { intro h, cases h with m hm, cases hm with n hn,
    have a := scale x m,
    rw hn.2.2 at a,
    exact trans (valid_scale vy hn.2.1) a (eq.symm (scale y n)) }
end

-- 比值足以决定一个性质，当且仅当该性质不随等倍放大而改变。
theorem respects (Q : pair → Prop) :
  (∀ x y, valid x → valid y → ratio x y → (Q x ↔ Q y)) ↔
  (∀ x k, valid x → 0 < k → (Q x ↔ Q (enlarge k x))) :=
begin
  split,
  { exact λ h x k vx pos,h _ _ vx (valid_scale vx pos) (scale x k) },
  { intros h x y vx vy r, cases (common vx vy).mp r with m hm,
    cases hm with n hn, have a := h x m vx hn.1,
    rw hn.2.2 at a, exact a.trans (h y n vy hn.2.1).symm }
end

-- 直接读出第一项所得的性质可能依赖于所选表示。
theorem different_magnitudes :
  ∃ Q : pair → Prop, ∃ x y, valid x ∧ valid y ∧ ratio x y ∧ Q x ∧ ¬ Q y :=
begin
  refine ⟨λ p,p.1 = 1,(1,2),(2,4),nat.succ_pos _,nat.succ_pos _,rfl,rfl,_⟩,
  intro h, cases h
end

-- 零比零是伪中项。去掉传递引理的关键条件会得到假命题。
theorem zero_bridge :
  ratio (1,1) (0,0) ∧ ratio (0,0) (2,1) ∧ ¬ ratio (1,1) (2,1) :=
begin
  refine ⟨rfl,rfl,_⟩, intro h, cases h
end
end LL3M24

/-
LL3-M25 | 何时可以用唯一临界值表示质的变化
局部 -
边界 807
对读 749 763 801 815
复查 811
论题 §§99、101 把量、定量分开，§107 说与定在或质相联，§108 再说有些量变保持质，有些量变改质。把联系具体规定为二值标记 Q，何时能用一条界线读出新质？
解释 规定量取自然数，每个数上 Q 是否出现可判。新质由某一界值开始一直具备，是比原文更强的假设。另问至少一次局部保持加上至少一次变质，是否已足够推出它。
结论 存在有限界值且恰从此处起有 Q，当且仅当 Q 至少出现一次，且一旦出现就不随增加而丧失。界值唯一。量从零开始，若起初没有 Q，必有一对相邻量跨越该界值。
见证 界值二容许零到一保持，一到二改变。另取只在二成立的性质，兼有保持与改变，仍无单一界值。恒假虽向上封闭，却没有出现。恒真给出界值零但没有跨越。
译读 Quantität 量，Quantum 定量，Maß 度。界值只是测试某种联结形式的参数，不能把它倒读成每个 Quantum 的定义。
留白 量的可判定性、离散性和 Q 的持续性由解释者选择。原文未给经验界值。恢复另一度的过程也允许多次变化，单一界线不能覆盖这种情形。
-/
namespace LL3M25

def up (Q : ℕ → Prop) := ∀ m n, m ≤ n → Q m → Q n
def starts (Q : ℕ → Prop) (b : ℕ) := ∀ t, Q t ↔ b ≤ t

-- 给出一个满足点 n 即可在它之前有界地找到界值，不用无界选择。
theorem locate (Q : ℕ → Prop) (test : ∀ n, decidable (Q n)) (closed : up Q)
  (n : ℕ) : Q n → ∃ b, b ≤ n ∧ starts Q b :=
begin
  induction n with n ih,
  { intro h, exact ⟨0,nat.le_refl _,λ t,⟨λ _,nat.zero_le _,λ le,closed _ _ le h⟩⟩ },
  { intro h, cases test n with no yes,
    { refine ⟨n+1,nat.le_refl _,_⟩, intro t, split,
      { intro ht, cases @nat.le_total (n+1) t with le le, { exact le },
        cases nat.eq_or_lt_of_le le with e lt,
        { rw e },
        { exact false.elim (no (closed t n (nat.le_of_lt_succ lt) ht)) } },
      { exact λ le,closed _ _ le h } },
    { cases ih yes with b hb,
      exact ⟨b,nat.le_trans hb.1 (nat.le_succ _),hb.2⟩ } }
end

-- 单一界值读法的两个条件一个也不能少。
theorem criterion (Q : ℕ → Prop) (test : ∀ n, decidable (Q n)) :
  (∃ b, starts Q b) ↔ ((∃ t, Q t) ∧ up Q) :=
begin
  split,
  { intro h, cases h with b hb,
    exact ⟨⟨b,(hb b).mpr (nat.le_refl _)⟩,
      λ m n e hm,(hb n).mpr (nat.le_trans ((hb m).mp hm) e)⟩ },
  { intro h, cases h.1 with n hn,
    cases locate Q test h.2 n hn with b hb, exact ⟨b,hb.2⟩ }
end

-- 两个声称完整表示同一个性质的界值必然重合。
theorem unique {Q : ℕ → Prop} {a b : ℕ} (x : starts Q a) (y : starts Q b) : a = b :=
nat.le_antisymm ((x b).mp ((y b).mpr (nat.le_refl _))) ((y a).mp ((x a).mpr (nat.le_refl _)))

-- 起点不具新质的条件保证真有一次相邻跨越。
theorem crossing {Q : ℕ → Prop} {b : ℕ} (h : starts Q b) (old : ¬ Q 0) :
  ∃ n, (¬ Q n) ∧ Q (n+1) ∧ n+1 = b :=
begin
  cases b with n,
  { exact false.elim (old ((h 0).mpr (nat.le_refl _))) },
  { exact ⟨n, λ q,nat.lt_irrefl n ((h n).mp q),(h _).mpr (nat.le_refl _),rfl⟩ }
end

def early (Q : ℕ → Prop) := (¬ Q 0) ∧ (¬ Q 1) ∧ Q 2

-- 头三次读数完全相同，两种联系却只有一种在全域可由界值表示。
theorem return_case :
  ∃ P Q : ℕ → Prop, early P ∧ early Q ∧ starts P 2 ∧ ¬ (∃ b, starts Q b) :=
begin
  refine ⟨λ n,2 ≤ n,λ n,n = 2,
    ⟨nat.not_succ_le_zero _,nat.lt_irrefl 1,nat.le_refl _⟩,⟨_,_,rfl⟩,λ n,iff.rfl,_⟩,
  { intro h, cases h }, { intro h, cases h },
  { intro h, cases h with b hb,
    have wrong : (3:ℕ) = 2 := (hb 3).mpr (nat.le_trans ((hb 2).mp rfl) (nat.le_succ 2)),
    cases wrong }
end

def crosses (Q : ℕ → Prop) := ∃ n, (¬ Q n) ∧ Q (n+1)

-- 空性质无有限界值，处处成立者虽有界值零，却不发生跨越。
theorem degenerate :
  up (λ _,false) ∧ ¬ (∃ b, starts (λ _,false) b) ∧
  starts (λ _,true) 0 ∧ ¬ crosses (λ _,true) :=
begin
  refine ⟨λ m n _ h,h,_,λ t,⟨λ _,nat.zero_le _,λ _,trivial⟩,_⟩,
  { intro e, cases e with b h, exact (h b).mpr (nat.le_refl _) },
  { intro e, cases e with n h, exact h.1 trivial }
end
end LL3M25

/-
LL3-M26 | 在结果中保存前项，须能追溯哪一段
局部 -
边界 655 823
对读 831 833 1655 1663
复查 -
论题 从 §84 的进展读至 §111 的回顾。若把“内含”加强为到达结果后还能判断前项的某一规定，检查所有到达终点的路线，能保证中间阶段已保存该规定吗？
解释 R、S 是两段可多值的关系。保存 P 意指存在终点谓词，沿每一条允许路线都与起点的 P 同真同假。分段保存还要求中间有同样的读法，且此读法沿从可达中间点出发的所有第二段路线都得保存。
结论 分段保存必有整体保存。若第一段可达的每个中间点都能续行，反向成立。若要求对所有起点标记和第一段关系都有反向，能续行又是必要条件，只用两个起点就可测出。另给出单段可读的充要条件。
见证 两起点分别通向可完成的不同支路，还都通向同一个死端。终点能区分起点，死端却已不能。起点各有完整路线仍不足够。反过来，硬把从未到达的分岔也纳入保存要求，可能把两条本来分得开的路线混为一谈。
译读 §111 的 als aufgehobene in sich enthält 只提示结果与前项不宜割断。本试验把“保存某规定”解释为可判读，不把过渡设为物理时间。
留白 并未要求前项的直接形式原样重现。原文没有指定要保存的谓词，读得出某规定也没有证明存在深入自身、质与量的相互过渡或成为本质的必然性。
-/
namespace LL3M26
variables {X Y Z : Type}

def via (R : X → Y → Prop) (S : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, R x y ∧ S y z
def conveys (R : X → Y → Prop) (P : X → Prop) (B : Y → Prop) :=
  ∀ x y, R x y → (P x ↔ B y)
def keeps (R : X → Y → Prop) (P : X → Prop) :=
  ∃ B, conveys R P B
def accessible (R : X → Y → Prop) (y : Y) := ∃ x, R x y
def after (R : X → Y → Prop) (S : Y → Z → Prop) (y : Y) (z : Z) :=
  accessible R y ∧ S y z
def stages (R : X → Y → Prop) (S : Y → Z → Prop) (P : X → Prop) :=
  ∃ B, conveys R P B ∧ keeps (after R S) B

-- 能够在结果中读出 P 恰在汇合的两起点对 P 总是一致时。
theorem readable (R : X → Y → Prop) (P : X → Prop) :
  keeps R P ↔ (∀ x u y, R x y → R u y → P x → P u) :=
begin
  split,
  { intro h, cases h with B hb, exact λ x u y a b px,(hb u y b).mpr ((hb x y a).mp px) },
  { intro h, refine ⟨λ y,∃ u, R u y ∧ P u,_⟩, intros x y a,
    refine ⟨λ px,⟨x,a,px⟩,_⟩, intro t, cases t with u hu, exact h u x y hu.1 a hu.2 }
end

-- 每段保留指定的读法，即可沿整条关系保留它。
theorem compose {R : X → Y → Prop} {S : Y → Z → Prop} {P : X → Prop}
  (h : stages R S P) : keeps (via R S) P :=
begin
  cases h with B hb, cases hb.2 with C hc, refine ⟨C,_⟩,
  intros x z e, cases e with y hy, exact (hb.1 x y hy.1).trans (hc y z ⟨⟨x,hy.1⟩,hy.2⟩)
end

-- 若所有可达中间点可续行，从保留至终点反推分段保留。
theorem factor (R : X → Y → Prop) (S : Y → Z → Prop) (P : X → Prop)
  (serial : ∀ y, accessible R y → ∃ z, S y z) (h : keeps (via R S) P) : stages R S P :=
begin
  cases h with C hc,
  let B : Y → Prop := λ y, (∃ x, R x y ∧ P x),
  refine ⟨B,_,C,_⟩,
  { intros x y hxy, refine ⟨λ p,⟨x,hxy,p⟩,_⟩,
    intro b, cases b with u hu, cases serial y ⟨x,hxy⟩ with z hz,
    exact (hc x z ⟨y,hxy,hz⟩).mpr ((hc u z ⟨y,hu.1,hz⟩).mp hu.2) },
  { intros y z e, split,
    { intro b, cases b with x hx, exact (hc x z ⟨y,hx.1,e.2⟩).mp hx.2 },
    { intro cz, cases e.1 with x hx,
      exact ⟨x,hx,(hc x z ⟨y,hx,e.2⟩).mpr cz⟩ } }
end

-- 要求反推法对任意第一段与任意标记有效，可构造地推出每个中间点都有后继。
theorem universal (S : Y → Z → Prop) :
  (∀ (R : bool → Y → Prop) (P : bool → Prop), keeps (via R S) P → stages R S P) ↔
  (∀ y, ∃ z, S y z) :=
begin
  split,
  { intros h y,
    let R : bool → Y → Prop := λ _ v, v = y,
    let P : bool → Prop := λ x, x = tt ∨ ∃ z, S y z,
    have whole : keeps (via R S) P,
    { refine ⟨λ _,true,_⟩, intros x z e,
      cases e with u hu, cases hu with q s, change u = y at q, subst u,
      exact ⟨λ _,trivial,λ _,or.inr ⟨z,s⟩⟩ },
    cases h R P whole with B hb,
    have b := (hb.1 tt y rfl).mp (or.inl rfl),
    cases (hb.1 ff y rfl).mpr b with eq s, { cases eq }, { exact s } },
  { exact λ h R P,factor R S P (λ y _,h y) }
end

inductive mid | good (x : bool) | dead
open mid
def enter (x : bool) (y : mid) := y = good x ∨ y = dead
def exit_to (y : mid) (z : bool) := y = good z

-- 两个起点各有完整路径。它们如另在死端汇合，整体检验便会漏报。
theorem lost_branch :
  (∀ x, via enter exit_to x x) ∧ keeps (via enter exit_to) (λ x,x = tt) ∧
  ¬ stages enter exit_to (λ x,x = tt) :=
begin
  refine ⟨λ x,⟨good x,or.inl rfl,rfl⟩,⟨λ z,z = tt,_⟩,_⟩,
  { intros x z h, cases h with y hy, cases hy with a b,
    change y = good z at b, subst y, cases a with eq eq,
    { cases eq, exact iff.rfl }, { cases eq } },
  { intro h, cases h with B hb,
    have e := (hb.1 ff dead (or.inr rfl)).mpr ((hb.1 tt dead (or.inr rfl)).mp rfl),
    cases e }
end

def enters_only (x : bool) (y : mid) := y = good x
def forks (y : mid) (z : bool) := y = good z ∨ y = dead

-- 相反，若要求未曾到达的分叉也遵守第二段读法，就会过度限制终点区别。
theorem unseen_fork :
  (∀ y, ∃ z, forks y z) ∧
  stages enters_only forks (λ x,x = tt) ∧
  ¬ (∃ B, conveys enters_only (λ x,x = tt) B ∧ keeps forks B) :=
begin
  refine ⟨_,⟨λ y,y = good tt,_,⟨λ z,z = tt,_⟩⟩,_⟩,
  { intro y, cases y with x,
    { exact ⟨x,or.inl rfl⟩ }, { exact ⟨tt,or.inr rfl⟩ } },
  { intros x y e, change y = good x at e, subst y,
    split, { exact congr_arg good }, { intro e, cases e, exact rfl } },
  { intros y z h, cases h.1 with x r, change y = good x at r, subst y,
    cases h.2 with e e,
    { cases e, split, { intro u, cases u, exact rfl }, { exact congr_arg good } },
    { cases e } },
  { intro e, cases e with B h, cases h.2 with C c,
    have c1 := (c (good tt) tt (or.inl rfl)).mp ((h.1 tt _ rfl).mp rfl),
    have c0 := (c dead ff (or.inr rfl)).mp ((c dead tt (or.inr rfl)).mpr c1),
    have stuck := (h.1 ff _ rfl).mpr ((c (good ff) ff (or.inl rfl)).mpr c0),
    cases stuck }
end

end LL3M26

/-
LL3-M27 | 第三者在什么方面判同
局部 877 879
边界 861
对读 837 859 863 885
复查 881
论题 §117 在外在多样性的层面引入比较者，继而报告把相等和不等分派给同一基底的不同方面的处理。何时能把这种判同提升为所有方面都同，进而说是同一个？
解释 X 为对象，I 为可取的方面，f i x 给出第 i 方面的读数。比较者只准用所选的若干方面。读数相同只在所选方面上说。另问一个判断能否由这些读数不失真地作出。
结论 增加比较方面不会抹掉已发现的区别。若要任意对象判断在所选方面判同时都可相互替换，充要条件是所选读数联合分离对象。对某一新方面，不增加区别的充要条件只涉及那个方面。
见证 两个二值坐标中，各自单看都漏掉区别，合看能分离对象。同一对在横向相等而在纵向不等。另加一个不被读取的坐标，即使两个方面齐看仍不能推出严格同一。
译读 Gleichheit 取“相等”，Identität 取“同一”。Rücksichten 是考察方面。区分位置相同、方面相等与对象严格同一。
留白 形式化只到外在比较及该读法的限度。作者在 §118 反过来质疑孤立两面。§113 的自身关系与 §115 的具体同一不能凭这套读数穷尽。
-/
namespace LL3M27
variables {X I V : Type}

def same (f : I → X → V) (S : I → Prop) (x y : X) :=
  ∀ i, S i → f i x = f i y
def separates (f : I → X → V) (S : I → Prop) :=
  ∀ x y, same f S x y → x = y

-- 增加方面可使比较更细。删去方面则保留此前成立的相等。
theorem restrict (f : I → X → V) {S T : I → Prop} (sub : ∀ i, S i → T i)
  {x y} (h : same f T x y) : same f S x y :=
λ i si,h i (sub i si)

-- 增加指定方面不细化判同，恰好要求新读数已经由旧判同所决定。
theorem one_more (f : I → X → V) (S : I → Prop) (j : I) :
  (∀ x y, same f S x y ↔ same f (λ i,S i ∨ i = j) x y) ↔
  (∀ x y, same f S x y → f j x = f j y) :=
begin
  split,
  { exact λ h x y s, (h x y).mp s j (or.inr rfl) },
  { intros h x y, split,
    { intros s i e, cases e with a b,
      { exact s i a }, { subst i, exact h x y s } },
    { exact λ s i si,s i (or.inl si) } }
end

-- 若所有谓词均可代换，只需取等于指定对象这个谓词就迫使严格同一。
theorem all_substitutions (f : I → X → V) (S : I → Prop) :
  (∀ P : X → Prop, ∀ x y, same f S x y → P x → P y) ↔ separates f S :=
begin
  split,
  { exact λ h x y s, h (λ u,x = u) x y s rfl },
  { intros h P x y s p, exact (h x y s) ▸ p }
end

def read_two : bool → (bool × bool) → bool
| ff p := p.1
| tt p := p.2

-- 横向一同、纵向一异的具体一对，并非同一方面上同时相等又不等。
theorem mixed :
  same read_two (λ i,i = ff) (ff,ff) (ff,tt) ∧
  ¬ same read_two (λ i,i = tt) (ff,ff) (ff,tt) :=
begin
  split, { intros i h, subst i, exact rfl }, { intro h, have e := h tt rfl, cases e }
end

-- 这两项读数在二坐标模型里缺一不可，假定选取某项可以判定。
theorem both_needed (S : bool → Prop) [decidable (S ff)] [decidable (S tt)] :
  separates read_two S ↔ (S ff ∧ S tt) :=
begin
  split,
  { intro h, split,
    { by_cases a : S ff, { exact a },
      have e : (ff,ff) = (tt,ff),
      { apply h, intros i t, cases i, { exact false.elim (a t) }, { exact rfl } },
      cases e },
    { by_cases b : S tt, { exact b },
      have e : (ff,ff) = (ff,tt),
      { apply h, intros i t, cases i, { exact rfl }, { exact false.elim (b t) } },
      cases e } },
  { intros h x y e, cases x with a b, cases y with c d,
    have u : a = c := e ff h.1, have v : b = d := e tt h.2,
    subst c, subst d }
end

-- 语料中没有的方面，不能靠把已有方面全数用上来补回。
theorem hidden : ¬ separates (λ (i : bool) (x : (bool × bool) × bool),read_two i x.1)
  (λ _,true) :=
begin
  intro h, have e := h ((ff,ff),ff) ((ff,ff),tt) (λ _ _,rfl), cases e
end
end LL3M27

/-
LL3-M28 | “自己的他者”是否已经规定唯一配对
局部 -
边界 889
对读 707 723 873 891 893 901
复查 -
论题 §119 在相对于某一对方才是自己的意义上说每一端是对方的他者。仅有互为对方，沿对立关系走两次会回到哪里？
解释 O x y 读作 y 在这一关系中是 x 的对方。先分开有对方、相互性、唯一性和排除自身。用两步关系精确等于同一关系表达一种强读法。角色由额外映射标明。
结论 两步恰为严格同一，当且仅当各项有对方、关系相互且对方唯一。若只求回到原角色，在相互关系下充要条件是每项的所有对方具有同一角色。排除自身不随两步恒等自动成立。
见证 用两个角色、每角色两个位置，对异角色的任意一项均可连边。各有对方、相互且不自对，走两步可在同角色的不同位置间移动。恒等关系则满足强回返而不排除自身。
译读 sein Anderes 中的 sein 是物主词，译“它自己的他者”。所有格不自动给出集合论上的唯一量词。
留白 此处只查“双方互为其对方”可支持多强的回返。正负何以具有对立性、内在反思与相互构成超出这组关系条件。不从模型推出作者把对方理解为多值。
-/
namespace LL3M28
variables {X A : Type}

def twice (O : X → X → Prop) (x z : X) := ∃ y, O x y ∧ O y z
def reciprocal (O : X → X → Prop) := ∀ x y, O x y → O y x
def single (O : X → X → Prop) := ∀ x y z, O x y → O x z → y = z
def paired (O : X → X → Prop) := ∀ x, ∃ y, O x y

-- 从精确两步回返本身可得对方的存在与互相性。
theorem back (O : X → X → Prop) (h : ∀ x z, twice O x z ↔ x = z) :
  paired O ∧ reciprocal O :=
begin
  split,
  { intro x, cases (h x x).mpr rfl with y hy, exact ⟨y,hy.1⟩ },
  { intros x y r, cases (h y y).mpr rfl with z hz,
    have e := (h x z).mp ⟨y,r,hz.1⟩,
    rw e, exact hz.1 }
end

-- 因而两步恰为同一关系，等价于有对方、相互且单值。
theorem exact_return (O : X → X → Prop) :
  (∀ x z, twice O x z ↔ x = z) ↔ (paired O ∧ reciprocal O ∧ single O) :=
begin
  split,
  { intro h, have s := back O h, exact ⟨s.1,s.2,
      λ x y z a b,(h y z).mp ⟨x,s.2 x y a,b⟩⟩ },
  { intros h x z, split,
    { intro e, cases e with y hy, exact h.2.2 y x z (h.2.1 _ _ hy.1) hy.2 },
    { intro q, cases h.1 x with y hy, rw ← q, exact ⟨y,hy,h.2.1 _ _ hy⟩ } }
end

-- 弱到只求每条两步路的终点有相同角色，条件随之改变。
theorem on_roles (O : X → X → Prop) (s : reciprocal O) (f : X → A) :
  (∀ x z, twice O x z → f x = f z) ↔
  (∀ y x z, O y x → O y z → f x = f z) :=
begin
  split,
  { exact λ h y x z a b,h x z ⟨y,s _ _ a,b⟩ },
  { intros h x z r, cases r with y a, exact h y x z (s _ _ a.1) a.2 }
end

abbreviation place := bool × bool
def opposite (a b : place) := a.1 ≠ b.1

-- 异角色互对，各有对方且无自对。
theorem opposed : paired opposite ∧ reciprocal opposite ∧ (∀ x, ¬ opposite x x) :=
begin
  refine ⟨_,λ x y h e,h e.symm,λ x h,h rfl⟩,
  intro x, cases x with a b, cases a,
  { refine ⟨(tt,b),_⟩, intro h, cases h }, { refine ⟨(ff,b),_⟩, intro h, cases h }
end

-- 两步后角色相同，却可以改变在角色内的具体位置。
theorem role_without_person :
  (∀ x z, twice opposite x z → x.1 = z.1) ∧
  (∃ x z, twice opposite x z ∧ x ≠ z) :=
begin
  split,
  { apply (on_roles opposite opposed.2.1 prod.fst).mpr,
    intros y x z a b, cases y with i p, cases x with j q, cases z with k r,
    cases i; cases j; cases k; try { exact rfl },
    all_goals { try { exact false.elim (a rfl) } },
    all_goals { exact false.elim (b rfl) } },
  { refine ⟨(ff,ff),(ff,tt),⟨(tt,ff),_,_⟩,_⟩; intro h; cases h }
end

-- 恒等关系证明排除自身是额外条件。
theorem self_allowed : (∀ x z : bool, twice eq x z ↔ x = z) ∧ (∃ x : bool, x = x) :=
begin
  refine ⟨_,⟨ff,rfl⟩⟩, intros x z, split,
  { intro e, cases e with y hy, exact hy.1.trans hy.2 },
  { exact λ e,⟨x,rfl,e⟩ }
end
end LL3M28

/-
LL3-M29 | 对立端的自立与依赖要在哪种意义上冲突
局部 -
边界 845 901
对读 889 909 961 989
复查 -
论题 §120 既写自立又写只在对方中才有其规定，继而说设定的矛盾并转入根据。若自立强到允许任意重配，对另一端的依赖强到固定一端即确定另一端，二者能否相容？
解释 用 R a b 记允许的配合。重配只取已能出现的两端。依赖先强读成函数式确定。另直接比较“没有对方也有这一端”和“有这一端就有对方”的相冲。最后区分承载者在场与角色成立。
结论 任意重配等价于允许集为两端实际范围的直积。在函数式确定下，可重配当且仅当被确定一端没有两种不同的实际取值。以可缺少对方来读自立又与必须在场正面冲突。换成承载者可独现而角色须共现，则不再冲突。
见证 两个位置按相同编号配成两对，两边都能唯一确定对方却不能任意互换。另给三个场合，承载者可以各自单独出现，角色只在两者同时出现时才成立。
译读 selbständig 取“自立”，für sich 暂留“自为”。zu Grunde 处同时留意归于消亡和下文转入根据的用语联系。
留白 重配与函数依赖是为定位冲突所选的强假设。两主体相互依存不自动具备它们。将承载者同角色分层只是对照，未说明如何内在地扬弃双方，更未从矛盾推出根据。
-/
namespace LL3M29

variables {A B : Type}

def free_mix (R : A → B → Prop) :=
  ∀ a b c d, R a b → R c d → R a d
def fixed_by (R : A → B → Prop) :=
  ∀ a b d, R a b → R a d → b = d
def one_range (R : A → B → Prop) :=
  ∀ a b c d, R a b → R c d → b = d

-- 任意重配的强读法正是每一端只需各自有过一次可行配合。
theorem rectangle (R : A → B → Prop) :
  free_mix R ↔ ∀ a d, R a d ↔ (∃ b, R a b) ∧ ∃ c, R c d :=
begin
  split,
  { intros h a d, split,
    { exact λ r,⟨⟨d,r⟩,⟨a,r⟩⟩ },
    { intro k, cases k.1 with b u, cases k.2 with c v, exact h a b c d u v } },
  { exact λ h a b c d u v,(h a d).mpr ⟨⟨b,u⟩,⟨c,v⟩⟩ }
end

-- 只需一个方向严格决定，就能精确划出它与无限制重配相容的退化情形。
theorem degeneracy (R : A → B → Prop) (f : fixed_by R) :
  free_mix R ↔ one_range R :=
begin
  split,
  { exact λ h a b c d u v, f a b d u (h a b c d u v) },
  { intros h a b c d u v, rw ← h a b c d u v, exact u }
end

-- 两端有不同取值而相互确定时，重配确实失效。
theorem diagonal :
  fixed_by (@eq bool) ∧ fixed_by (λ a b : bool,b = a) ∧ ¬ free_mix (@eq bool) :=
begin
  refine ⟨λ _ _ _ p q,p.symm.trans q,λ _ _ _ p q,p.trans q.symm,_⟩,
  intro h, have bad := h ff ff tt tt rfl rfl, cases bad
end

-- 直接把自立理解成缺少对方时仍能当那个角色，必与在场要求相冲。
theorem incompatible (P N : A → Prop)
  (needs : ∀ s, P s → N s) : ¬ (∃ s, P s ∧ ¬ N s) :=
begin
  intro k, cases k with x h, exact h.2 (needs x h.1)
end

inductive scene | left | right | together
open scene
def bearer₁ (s : scene) := s ≠ right
def bearer₂ (s : scene) := s ≠ left
def role₁ (s : scene) := bearer₁ s ∧ bearer₂ s
def role₂ (s : scene) := bearer₂ s ∧ bearer₁ s

-- 承载者可以单独出现，角色却相互要求，并且实际有共同成立的场合。
theorem indexed :
  (∃ s, bearer₁ s ∧ ¬ bearer₂ s) ∧ (∃ s, bearer₂ s ∧ ¬ bearer₁ s) ∧
  (∀ s, role₁ s ↔ role₂ s) ∧ (∃ s, role₁ s ∧ role₂ s) :=
begin
  have a : bearer₁ together := by intro e; cases e,
  have b : bearer₂ together := by intro e; cases e,
  refine ⟨⟨left,_,λ n,n rfl⟩,⟨right,_,λ n,n rfl⟩,
    λ s,⟨λ h,⟨h.2,h.1⟩,λ h,⟨h.2,h.1⟩⟩,⟨together,⟨a,b⟩,⟨b,a⟩⟩⟩; intro e; cases e
end
end LL3M29

/-
LL3-M30 | 中介不再显露，能否反推原先直接
局部 -
边界 833 915
对读 837 857 873 909 917 923 929
复查 -
论题 §122 把实存说成恢复的直接性，仍带有中介。若结果只留下是否可通达，怎样区分原初的一步和已完成的多步？§112 对脱离前提的空结果之批评在此提供反问。
解释 R 是原先登记的一步，通达表示由至少一步组成的有限链。改把所有已达关系直接登记，再做同样的处理。看哪些边能按“中间没有另外两段”反求。
结论 再登记不改变通达范围。一切不可分段的通达都必是旧一步。恰在没有旧一步还能经两段通达实现时，才能用这条规则取回全部旧一步。在这个受限类中，通达相同即原关系相同。
见证 甲到乙、乙到丙的两步，另加甲到丙的直达后，所达不变，直达记录有别。在最短反例中，只有一个自环，它可分成两段，这条恢复规则连这一步也会抹去。
译读 Wiederherstellung 取“恢复”。此处刻意把“直接可用”同“最初就不经过别项”分开。Dasein 译定在，Existenz 译实存。
留白 关系闭包只检查一种遗忘中介过程的表述。原著的反思、自身关系与实存并非任意有限链。可分段也不等于在任何表示下都可删这条边，尤其在含环关系中。
-/
namespace LL3M30
variables {X : Type}

inductive reaches (R : X → X → Prop) : X → X → Prop
| one {x y} : R x y → reaches x y
| next {x y z} : R x y → reaches y z → reaches x z

def split_at (R : X → X → Prop) (x z : X) :=
  ∃ y, reaches R x y ∧ reaches R y z
def reduced (R : X → X → Prop) :=
  ∀ x z, R x z → ¬ split_at R x z
def bare (T : X → X → Prop) (x z : X) :=
  T x z ∧ ¬ (∃ y, T x y ∧ T y z)

-- 一条非空路线之后可继续接上另一条非空路线。
theorem concat {R : X → X → Prop} {x y z} (p : reaches R x y)
  (q : reaches R y z) : reaches R x z :=
begin
  induction p with u v e u v w e tail ih,
  { exact reaches.next e q }, { exact reaches.next e (ih q) }
end

-- 每条边都可改走另一条路线时，整段路线也可以逐项改走。
theorem simulate {R S : X → X → Prop} (replace : ∀ x y, R x y → reaches S x y)
  {x y} (p : reaches R x y) : reaches S x y :=
begin
  induction p with u v e u v w e tail ih,
  { exact replace u v e }, { exact concat (replace u v e) ih }
end

-- 将已达关系当作一步再求通达，不会带来新的可达项。
theorem flatten (R : X → X → Prop) (x y : X) :
  reaches (reaches R) x y ↔ reaches R x y :=
⟨simulate (λ _ _ e,e),reaches.one⟩

-- 不可分成两段的通达只能来自原先的一步。
theorem was_step (R : X → X → Prop) {x y} (h : bare (reaches R) x y) : R x y :=
begin
  cases h with p n, cases p with _ _ e _ z _ a b,
  { exact e }, { exact false.elim (n ⟨z,reaches.one a,b⟩) }
end

-- 用不可分段的条件恢复全部一步的确切范围。
theorem exact_reading (R : X → X → Prop) :
  (∀ x y, R x y ↔ bare (reaches R) x y) ↔ reduced R :=
⟨λ h x y e,((h x y).mp e).2, λ h x y,⟨λ e,⟨reaches.one e,h x y e⟩,was_step R⟩⟩

-- 在受限类中，通达相同必定原始边相同。
theorem determined {R S : X → X → Prop} (r : reduced R) (s : reduced S)
  (same : ∀ x y, reaches R x y ↔ reaches S x y) : ∀ x y, R x y ↔ S x y :=
begin
  intros x y, split,
  { intro e, apply was_step S, refine ⟨(same _ _).mp (reaches.one e),_⟩,
    intro k, cases k with z hz, exact r x y e ⟨z,(same _ _).mpr hz.1,(same _ _).mpr hz.2⟩ },
  { intro e, apply was_step R, refine ⟨(same _ _).mpr (reaches.one e),_⟩,
    intro k, cases k with z hz, exact s x y e ⟨z,(same _ _).mp hz.1,(same _ _).mp hz.2⟩ }
end

inductive vertex | a | b | c
open vertex
inductive link : vertex → vertex → Prop
| ab : link a b
| bc : link b c

-- 原先的两步路线与增添直达边的路线具有完全相同的通达结果。
theorem shortcut :
  ∃ S : vertex → vertex → Prop, (∀ x y, reaches link x y ↔ reaches S x y) ∧
  S a c ∧ ¬ link a c :=
begin
  refine ⟨reaches link,λ x y,(flatten link x y).symm,
    reaches.next link.ab (reaches.one link.bc),_⟩,
  intro e, cases e
end

-- 单点自环在不可分段规则下不能留下任何边。
theorem loop : ¬ bare (reaches (@eq unit)) () () :=
λ h,h.2 ⟨(),reaches.one rfl,reaches.one rfl⟩

end LL3M30

/-
LL3-M31 | 各有根据与无穷联系
局部 -
边界 -
对读 909 915 927 1125
复查 911 923
论题 §§121、123 之间，“每项另有根据”若在同一对象域内不断适用，能否因此说实际有无穷多不同的项？有根据的含义又能否兼取一种逐层终止的追问？
解释 R y x 只记录 y 被列为 x 的根据。总要求为每个 x 另有不同的 y。链长数追问的步数。终止读法把可终止项归纳生成，每一项必须先让所有直接根据可终止，空的根据集亦准。给定明确选取函数时再讨论整条序列。
结论 总要求等价于每个起点都有任意指定有限长度的异项相接链。没有任何一点能兼满足上述归纳终止。另给显式选取函数即可造出无限步的序列，无回路还保证不会重访。
见证 二点互指符合总要求，可走任意多步却第二步就返回。自然数 n 取 n 加一为根据，同样符合要求，却沿该方向严格递增。故无穷步数、无穷不同项和良基性必须分开。
译读 Grund 取“根据”，先不取“原因”。unendlicher Zusammenhang 的不同强度在这里是待比较的解释，不把任一图论条件当作原句的唯一译义。
留白 同域和每一步都是异项是加强读法。此处没有定义“充足”，也没有证明每物必有根据。旧 Audit.S121 只从异项根据推出存在根据，旧 §123 的布尔反例没有构造二点链。
-/
namespace LL3M31

variables {X : Type}
def other (R : X → X → Prop) := ∀ x, ∃ y, R y x ∧ y ≠ x

inductive chain (R : X → X → Prop) : X → ℕ → Prop
| stop (x) : chain x 0
| grow {x y n} : R y x → y ≠ x → chain y n → chain x (n+1)

inductive founded (R : X → X → Prop) : X → Prop
| point (x) : (∀ y, R y x → founded y) → founded x

-- 逐项的要求恰好可延长到每一种有限长度。这里不需要同时选择所有根据。
theorem arbitrary_length (R : X → X → Prop) :
  other R ↔ (∀ n x, chain R x n) :=
begin
  split,
  { intro h, intro n, induction n with n ih,
    { exact chain.stop },
    { intro x, cases h x with y hy, exact chain.grow hy.1 hy.2 (ih y) } },
  { intros h x, cases h 1 x with _ _ y _ r d t, exact ⟨y,r,d⟩ }
end

-- 若总能追问，在逐层由已终止者向上生成的类型中找不到一个这样的项。
theorem no_foundation {R : X → X → Prop} (h : other R) (x : X) :
  ¬ founded R x :=
begin
  intro f, induction f with a prev ih,
  cases h a with b hb, exact ih b hb.1
end

def walk (g : X → X) (x : X) : ℕ → X
| 0 := x
| (n+1) := g (walk n)

-- 给出选取函数才明确写下一条贯穿所有步数的序列。
theorem sequence {R : X → X → Prop} (g : X → X)
  (pick : ∀ x, R (g x) x ∧ g x ≠ x) (x : X) (n : ℕ) :
  R (walk g x (n+1)) (walk g x n) ∧ walk g x (n+1) ≠ walk g x n :=
pick _

-- 以正步数定义无回路，它恰好保证对每个起点都绝不重访。
theorem no_revisit (g : X → X) :
  (∀ x n, walk g x (n+1) ≠ x) ↔
  (∀ x i n, walk g x (i+(n+1)) ≠ walk g x i) :=
begin
  have shift : ∀ x i n, walk g x (i+n) = walk g (walk g x i) n,
  { intros x i n, induction n with n ih, { exact rfl },
    { exact congr_arg g ih } },
  split,
  { intros h x i n, rw shift, exact h _ n },
  { intros h x n, have s := h x 0 n, rw [nat.zero_add] at s, exact s }
end

def swap : bool → bool
| ff := tt
| tt := ff

-- 二点互指可无限延长，然而总在两步后回到起点。
theorem two_cycle :
  other (λ y x,y = swap x) ∧ (∀ x, walk swap x 2 = x) :=
begin
  split, { intro x, refine ⟨swap x,rfl,_⟩, cases x; intro e; cases e },
  { intro x, cases x; exact rfl }
end

-- 在自然数上也能给出没有回访的另一种实现。
theorem endless_new :
  other (λ y x : ℕ,y = x+1) ∧ (∀ x i n, walk nat.succ x (i+(n+1)) ≠ walk nat.succ x i) :=
begin
  split,
  { exact λ x,⟨x+1,rfl,nat.succ_ne_self _⟩ },
  { apply (no_revisit _).mp, intros x n,
    have at_step : ∀ k, walk nat.succ x k = x + k,
    { intro k, induction k with k ih, { exact rfl }, { exact congr_arg nat.succ ih } },
    rw at_step, intro h,
    have gt : x < x + (n+1) := nat.lt_add_of_pos_right (nat.succ_pos _),
    rw [h] at gt, exact nat.lt_irrefl x gt }
end
end LL3M31

/-
LL3-M32 | 失去此质与仍是此物
局部 937
边界 -
对读 703 711 927 935 943 961
复查 -
论题 §125 先把“有”引入为属性与物的关系，再说某物失去它的质就不再是这一某物。能否反过来，只凭没有失去任何一项单独不可缺的规定，就断言仍是此物？
解释 固定一个参照物和它原有的一批规定 I。T i 表示考察时还保有第 i 项。L T 由独立判准给出，表示保有这种组合时承认同一持存。凡在每种可持存组合中都保留的规定，称为逐项必要。只研究损失模式可描述的判准。
结论 丧失逐项必要的规定就不能按 L 持存。用一张必需项清单充分而必要地重建 L，恰要求增加保留项总不破坏持存，且所有逐项必要者单独组成的组合也允许持存。若有此清单，必需项逐一唯一。
见证 两种规定至少保留一项就可持存。两项各自都能失去，合在一起却不能同时失去。另取两项须同步保留或同步失去的判准。它许可最小组合与原有全组合，却排斥中间只保留一项的情形。
译读 Etwas 译“某物”，Ding 译“物”，Haben 译“有”或“具有”。原文没有说每一属性都无关紧要。
留白 判准 L 是显式外加参数。本模型没有把属性集定义成物本身，也不判定某个现实对象究竟有哪些质。仅凭损失模式不足以描述数值上同一物的全部延续问题。段末语法类比另行保留。
-/
namespace LL3M32

variables {I : Type}
def contains_all (T K : I → Prop) := ∀ i, K i → T i
def required (L : (I → Prop) → Prop) (i : I) := ∀ T, L T → T i
def by_list (L : (I → Prop) → Prop) (K : I → Prop) :=
  ∀ T, L T ↔ contains_all T K
def increasing (L : (I → Prop) → Prop) :=
  ∀ S T, L S → contains_all T S → L T

-- 否决方向不需要假设一张充分的清单存在。
theorem loss {L : (I → Prop) → Prop} {i : I}
  (needed : required L i) {T : I → Prop} (gone : ¬ T i) : ¬ L T :=
λ h,gone (needed T h)

-- 假如能给出充要清单，清单上的每一项恰是逐项必要者。
theorem canonical {L : (I → Prop) → Prop} {K : I → Prop} (h : by_list L K) (i : I) :
  K i ↔ required L i :=
⟨λ ki T t,(h T).mp t i ki, λ r,r K ((h K).mpr (λ j v,v))⟩

-- 清单的存在同时要求向上封闭和最小的必要组合自身足够。
theorem reconstruct (L : (I → Prop) → Prop) :
  (∃ K, by_list L K) ↔ (increasing L ∧ L (required L)) :=
begin
  split,
  { intro h, cases h with K k, split,
    { exact λ S T s u,(k T).mpr (λ i ki,u i ((k S).mp s i ki)) },
    { exact (k _).mpr (λ i,(canonical k i).mp) } },
  { intro h, refine ⟨required L,_⟩, intro T,
    exact ⟨λ t i r,r T t, h.1 _ T h.2⟩ }
end

def at_least_one (T : bool → Prop) := T ff ∨ T tt

-- 两种允许的保留方式，合并其损失则不再允许。
theorem jointly_needed :
  increasing at_least_one ∧ (∀ i, ¬ required at_least_one i) ∧
  ¬ at_least_one (λ _,false) ∧ ¬ (∃ K, by_list at_least_one K) :=
begin
  have none : ∀ i, ¬ required at_least_one i,
  { intro i, cases i,
    { intro h, have e := h (λ j,j = tt) (or.inr rfl), cases e },
    { intro h, have e := h (λ j,j = ff) (or.inl rfl), cases e } },
  refine ⟨_,none,_,_⟩,
  { intros S T s u, cases s with s s, { exact or.inl (u ff s) }, { exact or.inr (u tt s) } },
  { intro h, cases h with a b, { exact a }, { exact b } },
  { intro h, cases ((reconstruct _).mp h).2 with a b,
    { exact none ff a }, { exact none tt b } }
end

def together (T : bool → Prop) := T ff ↔ T tt

-- 反向的独立性检验。许可最小组合与原有全组合仍不保证向上封闭。
theorem fail_increase :
  together (required together) ∧ together (λ _,true) ∧ ¬ increasing together :=
begin
  have never : ∀ i, ¬ required together i := λ i h,h (λ _,false) iff.rfl,
  refine ⟨⟨λ h,false.elim (never ff h),λ h,false.elim (never tt h)⟩,iff.rfl,_⟩,
  intro h,
  have bad := h (λ _,false) (λ i,i = ff) iff.rfl (λ i p,false.elim p),
  have e := bad.mp rfl, cases e
end
end LL3M32

/-
LL3-M33 | 外在改形与保留全部内容
局部 -
边界 983
对读 953 971 977 989
复查 985
论题 §133 区分对内容无关紧要的外在形式与在自身中反思的形式。若暂用“经准许的改形仍不变”来测试内容，某个不变标记就能说尽一切这样的内容吗？
解释 R 先登记哪些改形可当作纯外在变化。P 是对每一步都双向保持的判断，f 是提议的内容标记。两项若能由有限步正走、反走或停留相接，称为连通。判断可由标记表达，是指存在一个只看标记的等价判断。
结论 所有标记判断都在改形下保持，恰要求改形保持标记。所有不变判断都可由标记表达，恰要求同标记者必连通。两向同时成立，标记相同才恰好表示连通。
见证 只能改第二个坐标。第一坐标既不变又足够。一个常量虽不变却遗漏第一坐标。取完整坐标不会遗漏，但连纯外在变化也一并区分。
译读 äußerliche Form 暂译“外在形式”。Gesetz der Erscheinung 译“现象的规律”。稳定性只是这里选择的检验方向。
留白 本模型先指定何为外在变化，从未由形式推导出这张清单。即使完整描述了全部不变量，也未推出其必然性或把它们自动认作规律。内在形式与内容互转仍是独立问题。
-/
namespace LL3M33
variables {X V : Type}
def invariant (R : X → X → Prop) (P : X → Prop) :=
  ∀ x y, R x y → (P x ↔ P y)

inductive linked (R : X → X → Prop) : X → X → Prop
| stay (x) : linked x x
| along {x y} : R x y → linked x y
| rev {x y} : linked x y → linked y x
| join {x y z} : linked x y → linked y z → linked x z

-- 不变判断沿正反改形的任何有限组合保持。
theorem transport {R : X → X → Prop} {P : X → Prop} (h : invariant R P)
  {x y} (e : linked R x y) : P x ↔ P y :=
begin
  induction e with u u v r u v p ih u v w p q ih1 ih2,
  { exact iff.rfl }, { exact h _ _ r }, { exact ih.symm }, { exact ih1.trans ih2 }
end

-- 标记不能在任何纯外在变化中改变，恰等于每个只看标记的判断都保持。
theorem sound (R : X → X → Prop) (f : X → V) :
  (∀ Q : V → Prop, invariant R (λ x,Q (f x))) ↔
  (∀ x y, R x y → f x = f y) :=
begin
  split,
  { exact λ h x y r,(h (λ u,f x = u) x y r).mp rfl },
  { intros h Q x y e, change Q (f x) ↔ Q (f y), rw h x y e }
end

-- 哪些标记能表达全部不变判断？用“连到指定项”这一判断测试必要性。
theorem complete (R : X → X → Prop) (f : X → V) :
  (∀ P, invariant R P → ∃ Q : V → Prop, ∀ x, P x ↔ Q (f x)) ↔
  (∀ x y, f x = f y → linked R x y) :=
begin
  split,
  { intros h x y eq,
    have inv : invariant R (linked R x) := λ u v e,
      ⟨λ p,linked.join p (linked.along e),λ q,linked.join q (linked.rev (linked.along e))⟩,
    cases h _ inv with Q hq,
    have at_y := (hq x).mp (linked.stay x),
    rw eq at at_y, exact (hq y).mpr at_y },
  { intros h P inv, refine ⟨λ u,∃ x, f x = u ∧ P x,_⟩,
    intro y, split, { exact λ py,⟨y,rfl,py⟩ },
    { intro a, cases a with x hx, exact (transport inv (h x y hx.1)).mp hx.2 } }
end

abbreviation point := bool × bool
def toggle (x y : point) := x.1 = y.1 ∧ x.2 ≠ y.2

-- 允许改动第二坐标但不得改变第一坐标。第一坐标恰好区分连通类。
theorem adequate (x y : point) : x.1 = y.1 ↔ linked toggle x y :=
begin
  split,
  { intro e, cases x with a b, cases y with c d, change a = c at e,
    subst c, cases b; cases d; try { exact linked.stay _ },
    all_goals { refine linked.along ⟨rfl,_⟩, intro f, cases f } },
  { intro p,
    have stable : invariant toggle (λ z,x.1 = z.1) :=
      (sound toggle prod.fst).mpr (λ u v h,h.1) (λ i,x.1 = i),
    exact (transport stable p).mp rfl }
end

-- 常量标记过粗，逐项原样登记又过细。
theorem two_failures :
  (∀ x y, toggle x y → (λ _ : point,()) x = (λ _,()) y) ∧
  (∃ x y, ¬ linked toggle x y) ∧ (∃ x y, toggle x y ∧ x ≠ y) :=
begin
  refine ⟨λ _ _ _,rfl,⟨(ff,ff),(tt,ff),_⟩,⟨(ff,ff),(ff,tt),⟨rfl,_⟩,_⟩⟩,
  { intro h, have e := (adequate _ _).mpr h, cases e },
  { intro h, cases h }, { intro h, cases h }
end
end LL3M33

/-
LL3-M34 | 能分别充当部分，能否共同构成整体
局部 -
边界 989
对读 935 1451
复查 995 1001
论题 §134 说有别者只在关联中才是其所是，§135 举整体和部分。若清单给出了每个位置上曾充当部分的对象，从清单直接重组会不会丢掉构成关系？
解释 I 为位置，X 为可独立存在的承载者，W 规定哪些配置组成所讨论的整体。“在该位置曾可用”要求有一个完整配置作证。以有限列表覆盖所有位置且位置相等可判，另假定至少有一个完整配置，而且 W 对逐点相同者给同样判断。
结论 在这几个条件下，按各位置可用者任意重组仍能成为整体，当且仅当在每个完整配置中单独任换一个位置为可用者都不会破坏整体。证明逐位替换，不用一次挑选全部局部见证。
见证 两个位置要由不同物占据。两物都能在各位置出现，却不能把同一物放到两处。各位置清单与完全不限制的制度相同，允许的整体不同。无位置又无合法配置时，单换条件空真。
译读 Teile 译“部分”。selbständig 先就对象可以独存来读。这里的配置刻画作为某整体之部分的资格。
留白 位置、有限性与配置规则都是参数。不能把从外面排列对象当成作者所要求的全部内在关系，也不从空清单推出一个现实整体。旧 §135 只作命题式必要条件检查。
-/
namespace LL3M34

variables {I X : Type}
def available (W : (I → X) → Prop) (i : I) (x : X) :=
  ∃ a, W a ∧ a i = x
def arbitrary_mix (W : (I → X) → Prop) :=
  ∀ a : I → X, (∀ i, available W i (a i)) → W a
def local_change (W : (I → X) → Prop) :=
  ∀ (a b : I → X) i, W a → available W i (b i) → (∀ j, j ≠ i → b j = a j) → W b

-- 在有限位置表上逐位换入目标值，仍保持整体的成立。
theorem install [decidable_eq I] (W : (I → X) → Prop) (h : local_change W)
  (start : ∃ a, W a) (goal : I → X) (possible : ∀ i, available W i (goal i))
  (l : list I) : ∃ a, W a ∧ ∀ i, i ∈ l → a i = goal i :=
begin
  induction l with i l ih,
  { cases start with a ha, refine ⟨a,ha,_⟩, intros j e, cases e },
  { cases ih with a ha,
    let b : I → X := λ j, if j = i then goal j else a j,
    have bi : b i = goal i := if_pos rfl,
    have other : ∀ j, j ≠ i → b j = a j := λ j ne,if_neg ne,
    have good : available W i (b i), { rw bi, exact possible i },
    refine ⟨b,h a b i ha.1 good other,_⟩,
    intros j e, by_cases eq : j = i,
    { subst j, exact bi },
    { cases list.eq_or_mem_of_mem_cons e with v v,
      { exact false.elim (eq v) }, { exact (other j eq).trans (ha.2 j v) } } }
end

-- 整体允许任意按位置重组，等价于每次只动一个位置也总能保持整体。
theorem criterion [decidable_eq I] (W : (I → X) → Prop)
  (start : ∃ a, W a) (l : list I) (cover : ∀ i, i ∈ l)
  (ext : ∀ a b : I → X, W a → (∀ i, a i = b i) → W b) :
  arbitrary_mix W ↔ local_change W :=
begin
  split,
  { intros h a b i ha good other, apply h, intro j,
    by_cases e : j = i,
    { subst j, exact good }, { exact ⟨a,ha,(other j e).symm⟩ } },
  { intros h goal ok, cases install W h start goal ok l with a ha,
    exact ext a goal ha.1 (λ i,ha.2 i (cover i)) }
end

def distinct (a : bool → bool) := a ff ≠ a tt
def flip : bool → bool
| ff := tt
| tt := ff

-- 两个合法配置已足以让每一对象都有过充当每种部分的资格。
theorem full_lists (i x : bool) : available distinct i x :=
begin
  have p : distinct id := by intro h; cases h,
  have q : distinct flip := by intro h; cases h,
  cases i; cases x,
  { exact ⟨id,p,rfl⟩ }, { exact ⟨flip,q,rfl⟩ },
  { exact ⟨flip,q,rfl⟩ }, { exact ⟨id,p,rfl⟩ }
end

-- 仅凭各位置清单，无法区分有限制与完全任意的两种组织。
theorem missing_relation :
  (∀ i x, available distinct i x ↔ available (λ _ : bool → bool,true) i x) ∧
  ¬ arbitrary_mix distinct :=
begin
  refine ⟨λ i x,⟨λ _,⟨λ _,x,trivial,rfl⟩,λ _,full_lists i x⟩,_⟩,
  intro h, exact h (λ _,ff) (λ i,full_lists i ff) rfl
end

-- 没有任何位置又没有可行配置时，单换条件不能保证存在整体。
theorem empty_case :
  local_change (λ _ : empty → unit,false) ∧ ¬ arbitrary_mix (λ _ : empty → unit,false) :=
begin
  refine ⟨λ a b i h _ _,h,_⟩, intro h, apply h (λ _,()), intro i, cases i
end
end LL3M34

/-
LL3-M35 | 力的表现、逐对辨别与一次可完成的识别
局部 -
边界 -
对读 999 1009 1013 1017
复查 1003 1005
论题 §136 一面说力与表现的内容相同，另一面又说联系的必然性尚缺。引入激发条件后，若每两种候选力都能在某一条件下表现不同，是否就有一个固定有限的办法辨认任一候选？
解释 候选 x 在刺激 i 下给二值反应 R x i。一个有限决策树可先看反应再选择下次刺激，最后报一个自然数。允许所有自然数刺激。模型只检验从表现反认候选这一附加要求。
结论 两个候选对所有刺激反应相同，当且仅当任意这样的树给出相同报告。反过来，候选两两可辨不保证有一棵统一的有限识别树。给候选加上明确自然数上界，反例中就能构造识别树。
见证 候选数 k 恰在刺激 k 时呈阳性。任意两数可用其中一数区别。每棵有限树却都在足够大的所有数上给出同一答案，因为沿连续阴性的分支只试过有限个数。
译读 Kraft 译“力”，Äußerung 译“表现”，Sollizitation 暂译“激发”。同一内容、可按条件预测、可唯一反推和能说明必然联系是四个问题。
留白 原段未提出决策树要求。这里排除的是一棵固定有限树，逐个试到某次阳性而没有统一步数上界的程序完全可能。实验、噪声和物理理论都未进入证明。
-/
namespace LL3M35

inductive tree
| report (n : ℕ) : tree
| ask (i : ℕ) (yes no : tree) : tree
open tree

variables {X : Type}
def run (R : X → ℕ → bool) (x : X) : tree → ℕ
| (report n) := n
| (ask i yes no) := cond (R x i) (run yes) (run no)

-- 逐次刺激均不可分，当且仅当每一棵有限且可按反应改问的树都不可分。
theorem tests (R : X → ℕ → bool) (x y : X) :
  (∀ i, R x i = R y i) ↔ (∀ t, run R x t = run R y t) :=
begin
  split,
  { intros h t, induction t with n i yes no ih it,
    { exact rfl },
    { rw [run,run,h i,ih,it] } },
  { intros h i, have e := h (ask i (report 0) (report 1)),
    change cond (R x i) (0:ℕ) 1 = cond (R y i) 0 1 at e,
    cases R x i; cases R y i; try { exact rfl },
    all_goals { cases e } }
end

def response (x i : ℕ) : bool := if x = i then tt else ff

-- 每两个不相同的候选都可用一个刺激区别。
theorem pairwise (x y : ℕ) (ne : x ≠ y) :
  ∃ i, response x i ≠ response y i :=
begin
  refine ⟨y,_⟩, unfold response, rw [if_neg ne,if_pos rfl], intro e, cases e
end

-- 沿连续阴性分支归纳。每一棵树都在某个界以上输出常数。
theorem tail_constant (t : tree) :
  ∃ b c : ℕ, ∀ k, b ≤ k → run response k t = c :=
begin
  induction t with n i yes no ih it,
  { exact ⟨0,n,λ _ _,rfl⟩ },
  { cases it with b hb, cases hb with c hc,
    refine ⟨(i+1)+b,c,_⟩, intros k hk,
    have ik : i < k := nat.le_trans (nat.le_add_right _ _) hk,
    have bk : b ≤ k := nat.le_trans (nat.le_add_left _ _) hk,
    have ne : k ≠ i, { intro h, rw h at ik, exact nat.lt_irrefl _ ik },
    have r : response k i = ff := if_neg ne,
    rw [run,r], exact hc k bk }
end

-- 因而不存在一棵在全部自然数上正确的有限树。
theorem no_uniform : ¬ (∃ t, ∀ k, run response k t = k) :=
begin
  intro h, cases h with t good,
  cases tail_constant t with b hb, cases hb with c hc,
  have u := (good b).symm.trans (hc _ (nat.le_refl _)),
  have v := (good (b+1)).symm.trans (hc _ (nat.le_succ b)),
  exact nat.succ_ne_self _ (v.trans u.symm)
end

def search : ℕ → tree
| 0 := report 0
| (n+1) := ask (n+1) (report (n+1)) (search n)

-- 有界情形下，逐次排除构成一棵有效的有限树。
theorem bounded (n : ℕ) : ∀ k, k ≤ n → run response k (search n) = k :=
begin
  induction n with n ih,
  { intros k h, exact (nat.eq_zero_of_le_zero h).symm },
  { intros k h, cases nat.eq_or_lt_of_le h with e lt,
    { have r : response k (n+1) = tt := if_pos e,
      rw [search,run,r], exact e.symm },
    { have ne : k ≠ n+1, { intro e, rw e at lt, exact nat.lt_irrefl _ lt },
      have r : response k (n+1) = ff := if_neg ne,
      rw [search,run,r], exact ih k (nat.le_of_lt_succ lt) } }
end
end LL3M35

/-
LL3-M36 | 每项都显现与同一表现显出全部内容
局部 -
边界 1013
对读 971 999 1009 1023 1035
复查 1017
论题 §§138–139 先从形式两端的同一内容说明双向关系。若同一对象可以在多种方式中表现，“没有未显的内容”按逐项来读，何时能加强成同一种表现完备地显出这一内容？
解释 I p 是内在内容项 p 成立，V o p 是方式 o 中显出 p。逐项同一指 I p 当且仅当某种表现显出 p，含不增添与不遗漏两面。合并条件要求任两方式都有一种可用方式，至少保留前两者显出的全部项目。
结论 逐项同一已保证任一表现不会添项。另有表现方式非空、全部内在项可列在有限表中时，有单一完备表现当且仅当合并条件成立。无限内容时，任意有限合并仍可能不够。
见证 两种表现各显一项，既无遗漏又无虚增，但不能兼显。改用自然数初段，每两段可并到较长一段，任一项也能显出，仍没有一段覆盖全部。
译读 manifestiert 暂译“显现出来”。本模型特意把“一切项都能显出”与“一次显出一切”分开。“同一总体”的较强要求保留为解释问题。
留白 原书未把总体列为内容清单，亦未说只在单独一次经验中显现。此处没有从双向覆盖推出力的运动或内外同一即现实性的整个论断。旧 §139 的逆否检验并未区分这两个量词。
-/
namespace LL3M36
variables {P O : Type}
def same_content (I : P → Prop) (V : O → P → Prop) :=
  ∀ p, I p ↔ ∃ o, V o p
def merges (V : O → P → Prop) :=
  ∀ a b, ∃ c, ∀ p, V a p ∨ V b p → V c p
def full (I : P → Prop) (V : O → P → Prop) :=
  ∃ o, ∀ p, V o p ↔ I p

-- 若任两方式可合并，则有限列中逐项有表现的部分能同时显出。
theorem gather (V : O → P → Prop) (start : O) (m : merges V)
  (l : list P) (visible : ∀ p, p ∈ l → ∃ o, V o p) :
  ∃ a, ∀ p, p ∈ l → V a p :=
begin
  induction l with x l ih,
  { refine ⟨start,_⟩, intros p h, cases h },
  { cases visible x (list.mem_cons_self _ _) with a ha,
    cases ih (λ p hp,visible p (list.mem_cons_of_mem _ hp)) with b hb,
    cases m a b with c hc, refine ⟨c,_⟩,
    intros p e, cases list.eq_or_mem_of_mem_cons e with eq rest,
    { subst p, exact hc _ (or.inl ha) }, { exact hc _ (or.inr (hb p rest)) } }
end

-- 反向无需有限性。单一完备表现自身就可合并任两种方式。
theorem must_merge {I : P → Prop} {V : O → P → Prop}
  (s : same_content I V) (h : full I V) : merges V :=
begin
  cases h with o ho, intros a b, refine ⟨o,_⟩, intros p e, apply (ho p).mpr,
  apply (s p).mpr, cases e with e e, { exact ⟨a,e⟩ }, { exact ⟨b,e⟩ }
end

-- 在给定全部项目的有限列举时，得到充要条件。
theorem criterion {I : P → Prop} {V : O → P → Prop} (s : same_content I V)
  (start : O) (l : list P) (enum : ∀ p, I p ↔ p ∈ l) :
  full I V ↔ merges V :=
begin
  refine ⟨must_merge s,_⟩, intro m,
  cases gather V start m l (λ p e,(s p).mp ((enum p).mpr e)) with a ha,
  exact ⟨a,λ p,⟨λ e,(s p).mpr ⟨a,e⟩,λ ip,ha p ((enum p).mp ip)⟩⟩
end

-- 两种方式各自只有一项，能逐项显尽，却不能同时显尽。
theorem separate_views :
  same_content (λ _,true) (@eq bool) ∧ ¬ full (λ _,true) (@eq bool) :=
begin
  refine ⟨λ p,⟨λ _,⟨p,rfl⟩,λ _,trivial⟩,_⟩,
  intro h, cases h with o ho, have e := ((ho ff).mpr trivial).symm.trans ((ho tt).mpr trivial),
  cases e
end

def stage (o p : ℕ) := p ≤ o

-- 每个有限要求可同显，不保证无限总体有一个完备的表现方式。
theorem finite_not_all :
  same_content (λ _,true) stage ∧ merges stage ∧ ¬ full (λ _,true) stage :=
begin
  refine ⟨λ p,⟨λ _,⟨p,nat.le_refl _⟩,λ _,trivial⟩,_,_⟩,
  { intros a b, cases @nat.le_total a b with le le,
    { exact ⟨b,λ p h,h.elim (λ e,nat.le_trans e le) (λ e,e)⟩ },
    { exact ⟨a,λ p h,h.elim (λ e,e) (λ e,nat.le_trans e le)⟩ } },
  { intro h, cases h with o ho, exact nat.lt_irrefl o ((ho (o+1)).mpr trivial) }
end

-- 即使没有任何内容项，有无一种表现方式也不能混同。
theorem no_view :
  same_content (λ _,false) (λ (_ : empty) (_ : unit),false) ∧
  merges (λ (_ : empty) (_ : unit),false) ∧ ¬ full (λ _,false) (λ (_ : empty) (_ : unit),false) :=
begin
  refine ⟨λ p,⟨λ h,false.elim h,_⟩,_,_⟩,
  { intro h, cases h with x e, exact e }, { intro a, cases a }, { intro h, cases h with x e, cases x }
end
end LL3M36

/-
LL3-M37 | 当“只看内在”本身成了外在考察
局部 -
边界 1023
对读 1013 1021 1025 1027 1029 1037 1039 1041 1043 1045
复查 1031
论题 §140 把本质当作仅仅内在的做法，本身就被评为一种外在考察。后面又把内在意向同外在行动相提。若评价要查二者是否相符，仅看一端会遗漏什么？
解释 R i o 表示所准许的意向与行动描述的配合。先借一套可比标记，以相等测试相符。考察方式只读意向，是说存在一个只收 i 的判准，在每个允许的配合上都能如实报告是否相符。“外在”对方法的评语不同于对行动的称呼。
结论 只读意向就足够，当且仅当每个有可能相符的意向不再有不相符的行动。只读行动有对偶条件。若每个意向都有相符的允许案例，前一条件会要求全部允许案例都相符。把仅取内在者局限于外壳，不推出所有考察者都永远如此。
见证 允许同一意向配以两种相反表现，只看意向即失效。有相符与不相符两类，仍可只靠行动分开，表明两种单面考察的条件并不等价。另用两个考察者区分受限批评与普遍禁令。
译读 Betrachtung 译“考察方式”。行动例把外在限定为行为，明确排除只看肉身外表。L1025–1029 是引诗，L1031 改写其条件，歌德诗句是脚注。参看校读专文。
留白 用相等测试相符是一个追加标准。没有做道德评判，没有把诗句当作黑格尔的前提，也没有以逻辑定理裁断哈勒或歌德的原意。作者对抽象的批评不止于信息不足。
-/
namespace LL3M37
variables {X : Type}

def by_inside (R : X → X → Prop) :=
  ∃ P : X → Prop, ∀ i o, R i o → (P i ↔ i = o)
def by_outside (R : X → X → Prop) :=
  ∃ P : X → Prop, ∀ i o, R i o → (P o ↔ i = o)

-- 内在一项足以判断是否相合的精确条件。无法相合的意向无需只有一种表现。
theorem inside_test (R : X → X → Prop) :
  by_inside R ↔ (∀ i o, R i i → R i o → i = o) :=
begin
  split,
  { intro h, cases h with P a, exact λ i o r s,(a i o s).mp ((a i i r).mpr rfl) },
  { intro h, refine ⟨λ x,R x x,_⟩, intros i o s,
    split, { exact λ r,h i o r s }, { intro e, subst o, exact s } }
end

-- 只据行动一项的对偶条件。
theorem outside_test (R : X → X → Prop) :
  by_outside R ↔ (∀ i o, R o o → R i o → i = o) :=
begin
  split,
  { intro h, cases h with P a, exact λ i o r s,(a i o s).mp ((a o o r).mpr rfl) },
  { intro h, refine ⟨λ x,R x x,_⟩, intros i o s,
    split, { exact λ r,h i o r s }, { intro e, subst o, exact s } }
end

-- 若每一意向都确有可能合乎其行动，单看意向的充分性会迫使全域没有偏离。
theorem diagonal (R : X → X → Prop) (can : ∀ i, R i i) :
  by_inside R ↔ (∀ i o, R i o → i = o) :=
⟨λ h i o,(inside_test R).mp h i o (can i),λ h,(inside_test R).mpr (λ i o _,h i o)⟩

def example_pair (i o : bool) := i = tt

-- 同一意向既有相符案例又有不符案例，两个方向的可判读性并不等价。
theorem asymmetric :
  example_pair tt tt ∧ example_pair tt ff ∧ ¬ by_inside example_pair ∧ by_outside example_pair :=
begin
  refine ⟨rfl,rfl,_,(outside_test _).mpr _⟩,
  { intro h, have e := (inside_test _).mp h tt ff rfl rfl, cases e },
  { intros i o a b, exact b.trans a.symm }
end

-- 批评某种考察的局限，不等于宣告无人能有更充分的考察。
theorem voices :
  ∃ isolated shell : bool → Prop,
    (∀ x, isolated x → shell x) ∧ (∃ x, isolated x) ∧ ¬ (∀ x, shell x) :=
begin
  refine ⟨λ x,x = tt,λ x,x = tt,λ x h,h,⟨tt,rfl⟩,_⟩,
  intro h, have e := h ff, cases e
end
end LL3M37

/-
LL3-M38 | 当下成立又可能，还差什么才能读出必然
局部 -
边界 1057 1067 1077
对读 1053 1059 1071 1093
复查 1063 1075
论题 §145 把可能和偶然的判定系于内容，§147 明说只用可能与现实的统一来表述必然仍太表面。试把三词译成现代的场景语义，这种译法能检出什么？
解释 w 是当前情形。S 是容许考虑的诸情形，P 是各情形上的内容判断。当前真、在某个容许情形中真、在每个容许情形中真，分别作为此处的现实、可能、必然。一般结论对所有判断量化。
结论 现实总蕴涵可能恰要求当前也被容许。在此条件下，仅靠当前真值和可能真值便能统一决定必然真值，恰要求没有不同于当前的容许情形。若把统一直接写成合取，同一限制连同当前获准均可反推。所有子范围上的可能判断还能精确检测内容在原范围内的逐点差别。
见证 两个情形都容许。一个判断处处真，另一个只在当前真。两者都是现实的、可能的，必然性却不同。故问题超出选错某个二元联结词。
译读 Möglichkeit、Wirklichkeit、Notwendigkeit 在这里明确作比较译读。尤其 Wirklichkeit 在原文有比当前真更厚的含义，Einheit 也没被指定为真值合取。
留白 这个结果只反驳指定语义下的简化。没有把黑格尔归入某个现代模态系统，也没有宣称原书以一组并列情形来解释条件、活动和必然。
-/
namespace LL3M38
variables {W : Type}
def can (S P : W → Prop) := ∃ u, S u ∧ P u
def must (S P : W → Prop) := ∀ u, S u → P u
def determined (S : W → Prop) (w : W) :=
  ∀ P Q : W → Prop, (P w ↔ Q w) → (can S P ↔ can S Q) → (must S P ↔ must S Q)

-- 一切当前真判断都可能，恰要求当前属于准许范围。
theorem reflexive (S : W → Prop) (w : W) :
  (∀ P : W → Prop, P w → can S P) ↔ S w :=
begin
  split,
  { intro h, cases h (λ u,u = w) rfl with u hu, exact hu.2 ▸ hu.1 },
  { exact λ sw P pw,⟨w,sw,pw⟩ }
end

-- 尝试任意仅看两个真值的规则，仍然必须排除其他情形。
theorem any_rule (S : W → Prop) (w : W) (sw : S w) :
  determined S w ↔ (∀ u, S u → u = w) :=
begin
  split,
  { intro h,
    have mt : must S (λ _,true) := λ _ _,trivial,
    exact (h (λ _,true) (λ u,u = w) ⟨λ _,rfl,λ _,trivial⟩
      ⟨λ _,⟨w,sw,rfl⟩,λ _,⟨w,sw,trivial⟩⟩).mp mt },
  { intros solo P Q now poss, split,
    { intros p u su, rw solo u su, exact now.mp (p _ sw) },
    { intros q u su, rw solo u su, exact now.mpr (q _ sw) } }
end

-- 不假定当前获准。直接合取恰好给出必然的范围只有当前这一个情形。
theorem as_and (S : W → Prop) (w : W) :
  (∀ P : W → Prop, (can S P ∧ P w) ↔ must S P) ↔
  (∀ u, S u ↔ u = w) :=
begin
  split,
  { intro h,
    have sw : S w := ((h S).mpr (λ u hu,hu)).2,
    have solo := (h (λ u,u = w)).mp ⟨⟨w,sw,rfl⟩,rfl⟩,
    exact λ u,⟨solo u,λ e,e.symm ▸ sw⟩ },
  { intros h P, have sw := (h w).mpr rfl, split,
    { intros e u su, rw (h u).mp su, exact e.2 },
    { intro all, exact ⟨⟨w,sw,all w sw⟩,all w sw⟩ } }
end

-- 固定候选范围，允许追问其每个子范围。此时所有可能判断相同与内容逐点相同等价。
theorem content_tests (S P Q : W → Prop) :
  (∀ T : W → Prop, (∀ x, T x → S x) → (can T P ↔ can T Q)) ↔
  (∀ x, S x → (P x ↔ Q x)) :=
begin
  split,
  { intros h x sx, have t := h (λ u,u = x) (λ u e,e.symm ▸ sx), split,
    { intro px, cases t.mp ⟨x,rfl,px⟩ with u hu, exact hu.1 ▸ hu.2 },
    { intro qx, cases t.mpr ⟨x,rfl,qx⟩ with u hu, exact hu.1 ▸ hu.2 } },
  { intros h T sub, split,
    { intro k, cases k with u a, exact ⟨u,a.1,(h u (sub _ a.1)).mp a.2⟩ },
    { intro k, cases k with u a, exact ⟨u,a.1,(h u (sub _ a.1)).mpr a.2⟩ } }
end

-- 当前和可能两项都为真，必然一项仍可不同。
theorem two_cases :
  ∃ P Q : bool → Prop, P tt ∧ Q tt ∧ can (λ _,true) P ∧ can (λ _,true) Q ∧
  must (λ _,true) P ∧ ¬ must (λ _,true) Q :=
begin
  refine ⟨λ _,true,λ u,u = tt,trivial,rfl,⟨tt,trivial,trivial⟩,⟨tt,trivial,rfl⟩,
    λ _ _,trivial,_⟩,
  intro h, have e := h ff trivial, cases e
end
end LL3M38

/-
LL3-M39 | 完整的条件圈与不能重复用的材料
局部 -
边界 1071 1083 1085 1087
对读 1057 1077 1081 1093
复查 1075
论题 §§146–148 把条件相对于另一事情来讨论，又说材料经活动进入事情的内容。若材料在用过以后不再作为原材料供支取，分别够用何时合起来也够用？
解释 I 为材料类别，J 为要实现的事项目录。D j i 是一件 j 所占用的 i 类份数。E j 表示有实施该项活动的能力。清单 L 允许同一事项出现多次。执行记录每一步实现的事项及新余量，未执行的规格本身不算交付。
结论 从初存量出发能按清单逐步实现且留下指定余量，恰要求每项活动可用，且各类初量等于清单总需求加该类余量。允许余量自定时，等式变为逐类覆盖。余量逐类唯一。单项都可办仍可在组合时失败。
见证 同一份材料单办甲或乙都足够，连续办两件却需两份。即使补为两份而缺少乙的实施能力，仍不能完成该清单。
译读 Bedingung 为条件，Sache 暂译事情，Tätigkeit 译活动。原文一个事情的内在规格与它取得外在实存分别由需求和成功执行来读。
留白 取量为自然数、逐次消耗、资源没有补给和无替代材料都是外加假设。此处只给出能够完成的确切条件，没有从能做推出一定去做。原文所说的活动不能完全化为库存核算。
-/
namespace LL3M39
variables {I J : Type}

def demand (D : J → I → ℕ) : list J → I → ℕ
| [] i := 0
| (j::L) i := D j i + demand L i

inductive make (D : J → I → ℕ) (E : J → Prop) : (I → ℕ) → list J → (I → ℕ) → Prop
| finish {s t : I → ℕ} : (∀ i, s i = t i) → make s [] t
| act {j : J} {L : list J} {s u t : I → ℕ} :
  E j → (∀ i, s i = D j i + u i) → make u L t → make s (j::L) t

def enabled (E : J → Prop) (L : list J) := ∀ j, j ∈ L → E j

-- 初量的去向是全部成品所用的材料和余量。反向证明构造每一步间的存量。
theorem ledger (D : J → I → ℕ) (E : J → Prop) (s : I → ℕ) (L : list J) (t : I → ℕ) :
  make D E s L t ↔
  (enabled E L ∧ ∀ i, s i = demand D L i + t i) :=
begin
  split,
  { intro h, induction h with x y st j l x u y ej used tail ih,
    { refine ⟨_,_⟩,
      { intros j e, cases e },
      { intro i, exact (st i).trans (nat.zero_add _).symm } },
    { refine ⟨_,_⟩,
      { intros a e, cases list.eq_or_mem_of_mem_cons e with q r,
        { subst a, exact ej }, { exact ih.1 a r } },
      { intro i,
        change x i = D j i + demand D l i + y i,
        rw [used i,ih.2 i,nat.add_assoc] } } },
  { revert s, induction L with j l ih,
    { intros s h, apply make.finish, intro i, exact (h.2 i).trans (nat.zero_add _) },
    { intros s h,
      let u := λ i, demand D l i + t i,
      refine make.act (h.1 j (list.mem_cons_self _ _)) _ (ih u _),
      { intro i, exact (h.2 i).trans (nat.add_assoc _ _ _) },
      { exact ⟨λ a ha,h.1 a (list.mem_cons_of_mem _ ha),λ i,rfl⟩ } } }
end

-- 若只要求存在余量，则材料审计可改为每一类均不短缺。
theorem feasible (D : J → I → ℕ) (E : J → Prop) (s : I → ℕ) (L : list J) :
  (∃ t, make D E s L t) ↔ (enabled E L ∧ ∀ i, demand D L i ≤ s i) :=
begin
  split,
  { intro h, cases h with t ht, have u := (ledger _ _ _ _ _).mp ht,
    refine ⟨u.1,_⟩, intro i, rw u.2 i, exact nat.le_add_right _ _ },
  { intro h, refine ⟨λ i,s i - demand D L i,(ledger _ _ _ _ _).mpr ⟨h.1,_⟩⟩,
    intro i, rw nat.add_comm, exact (nat.sub_add_cancel (h.2 i)).symm }
end

-- 相同清单完成后的余量逐类唯一，不要求不同实现有完全相同的过程见证。
theorem remainder {D : J → I → ℕ} {E : J → Prop} {s t u L}
  (a : make D E s L t) (b : make D E s L u) : ∀ i, t i = u i :=
begin
  intro i,
  have strip : ∀ a b c : ℕ, a+b = a+c → b = c,
  { intros a b c v, induction a with a ih, { rw [nat.zero_add,nat.zero_add] at v, exact v },
    rw [nat.succ_add,nat.succ_add] at v, exact ih (nat.succ.inj v) },
  exact strip _ _ _ ((((ledger _ _ _ _ _).mp a).2 i).symm.trans (((ledger _ _ _ _ _).mp b).2 i))
end

def one : bool → unit → ℕ := λ _ _,1
def open_job : bool → Prop := λ _,true
def stock (n : ℕ) : unit → ℕ := λ _,n

-- 同一份材料可以分别成就两项中的任一项，却不能连续成就两项。
theorem compete :
  (∀ j : bool, make one open_job (stock 1) [j] (stock 0)) ∧
  (¬ ∃ t, make one open_job (stock 1) [ff,tt] t) ∧
  make one open_job (stock 2) [ff,tt] (stock 0) :=
begin
  refine ⟨λ j,(ledger _ _ _ _ _).mpr ⟨λ _ _,trivial,λ i,rfl⟩,_,
    (ledger _ _ _ _ _).mpr ⟨λ _ _,trivial,λ i,rfl⟩⟩,
  intro h, exact nat.lt_irrefl 1 (((feasible _ _ _ _).mp h).2 ())
end

-- 足量材料不能越过缺失的活动。
theorem activity_needed :
  ¬ (∃ t, make one (λ j,j = ff) (stock 2) [ff,tt] t) :=
begin
  intro h, have e := ((feasible _ _ _ _).mp h).1 tt
    (list.mem_cons_of_mem _ (list.mem_cons_self _ _)), cases e
end
end LL3M39

/-
LL3-M40 | 可实行的路径与一定会实现
局部 -
边界 1077
对读 481 1071 1083 1085 1087 1089 1093 1099
复查 1075
论题 §147 在说条件齐备时事情必须成为现实的前后都谈活动。若把“必须”加强为不论取哪一个获准步骤都保证完成，需要怎样排除无事可做和反复拖延？
解释 R 是允许的步骤，G 是已完成。第一次达标后即停止。保证完成按归纳证明树读，叶子已完成，未到叶子处有后继且每个后继都有完成证明。另定义两个可分条件，在所有完成前可达点不停摆，以及完成前的步骤良基。
结论 对完成可判的情形，保证完成当且仅当上述两项同在。保证给出至少一条有限完成路线。即使每个可达点都随时可以完成，若选择可以无限拖延，仍推不出保证。
见证 待办点既能立即完成又能保持待办，完成始终可能却不能保证。另取没有后继的待办点，步骤良基却不保证完成。
译读 muß 暂用任一选择都保证达到结果这一强读法。§149 所说由环境圈中介与作为直接的两个方面需要连读，不能把“无条件”截成任意外部条件下结局一律相同。
留白 良基按归纳可达性表达，没有调用“找不到无穷支就有证明树”的经典等价。没有把黑格尔的必然性等同于过程终止，更未假定现实一定是按离散时间展开。
-/
namespace LL3M40
variables {X : Type}

inductive ensured (R : X → X → Prop) (G : X → Prop) : X → Prop
| done {x} : G x → ensured x
| advance {x} : (∃ y, R x y) → (∀ y, R x y → ensured y) → ensured x

inductive before (R : X → X → Prop) (G : X → Prop) (x : X) : X → Prop
| here : before x
| move {y z} : before y → ¬ G y → R y z → before z

inductive terminating (R : X → X → Prop) (G : X → Prop) : X → Prop
| step (x) : (∀ y, ¬ G x → R x y → terminating y) → terminating x

def live (R : X → X → Prop) (G : X → Prop) (x : X) :=
  ∀ y, before R G x y → ¬ G y → ∃ z, R y z

inductive possible (R : X → X → Prop) (G : X → Prop) : X → Prop
| now {x} : G x → possible x
| later {x y} : R x y → possible y → possible x

-- 归纳地构造一个达到结果的有限步骤证明。
theorem some_path {R : X → X → Prop} {G : X → Prop} {x}
  (h : ensured R G x) : possible R G x :=
begin
  induction h with a good a has rest ih,
  { exact possible.now good },
  { cases has with b e, exact possible.later e (ih b e) }
end

-- 在未完成部分沿任何允许步骤，保证都必须延续。
theorem inherits {R : X → X → Prop} {G : X → Prop} {x y}
  (h : ensured R G x) (p : before R G x y) : ensured R G y :=
begin
  induction p with a b prev ng e ih,
  { exact h },
  { cases ih with _ g _ enabled rest,
    { exact false.elim (ng g) }, { exact rest _ e } }
end

-- 从起点已知可推进，走一步后仍要在此后的每一个未完成点有可用步骤。
theorem tail_live {R : X → X → Prop} {G : X → Prop} {x y}
  (h : live R G x) (ng : ¬ G x) (e : R x y) : live R G y :=
begin
  intros z p, apply h z, induction p with a b u v w ih,
  { exact before.move before.here ng e }, { exact before.move ih v w }
end

-- 在所选强语义中，既须没有未完成的死端，也须沿所有未完成分支良基。
theorem criterion (R : X → X → Prop) (G : X → Prop) (test : ∀ x, decidable (G x)) (x : X) :
  ensured R G x ↔ (live R G x ∧ terminating R G x) :=
begin
  split,
  { intro h, split,
    { intros y p n, cases inherits h p with _ good _ has rest,
      { exact false.elim (n good) }, { exact has } },
    { induction h with a good a has rest ih,
      { exact terminating.step a (λ y n e,false.elim (n good)) },
      { exact terminating.step a (λ y _ e,ih y e) } } },
  { intro h, cases h with l t,
    induction t with a rest ih,
    cases test a with ng yes,
    { exact ensured.advance (l _ before.here ng)
        (λ y e,ih y ng e (tail_live l ng e)) },
    { exact ensured.done yes } }
end

def finished (x : bool) := x = tt
def wait_or_do (x y : bool) := x = ff

-- 待办时总有完成的选择，但反复选择拖延不受禁止。
theorem idle :
  (∀ x, possible wait_or_do finished x) ∧ live wait_or_do finished ff ∧
  ¬ ensured wait_or_do finished ff :=
begin
  refine ⟨_,_,_⟩,
  { intro x, cases x,
    { exact possible.later (show wait_or_do ff tt, from rfl) (possible.now rfl) },
    { exact possible.now rfl } },
  { intros x p ng, cases x,
    { exact ⟨tt,rfl⟩ }, { exact false.elim (ng rfl) } },
  { have impossible : ∀ x, ensured wait_or_do finished x → x = tt,
    { intros x h, induction h with a g a enabled rest ih, { exact g },
      { cases enabled with b r,
        have e := ih ff r, cases e } },
    intro h, have e := impossible ff h, cases e }
end

-- 无边系统在未完成点良基，却根本没有办法推进。
theorem dead :
  terminating (λ _ _ : bool,false) finished ff ∧
  ¬ ensured (λ _ _ : bool,false) finished ff :=
begin
  refine ⟨terminating.step ff (λ y n e,false.elim e),_⟩,
  intro h, cases h with _ g _ e u, { cases g }, { cases e with b eb, exact eb }
end
end LL3M40

/-
LL3-M41 | 把偶性列全，能否重建它们的过渡
局部 -
边界 1101 1105
对读 1099 1109
复查 -
论题 §§150–151 在谈偶性的总体时还限定内容属于过程。若解释者把总体改成所有能逐一见到的样态，这种汇编保留了哪些过渡资料？
解释 I 指可作开端的样态，R 指相邻过渡。run x l 是一条以 x 结束的许可记录，l 由近到远倒存前史。seen 抹掉前史。记录中每个样态都能直接辨认，过渡只取决于当前样态。
结论 一套过程的每条有限记录都出现在另一套里，恰要求开端被包含，且前者可到达的样态上的每一步都被后者允许。双向应用可恢复开端及可达部分的过渡。任意抄全无法到达之处的过渡则超出记录。
见证 所有自然数都可开头。原地不动和每次加一所见样态完全相同，0 到 1 的记录却只被后者允许。反过来，可取只允许从 0 开始的两个过程，在 1 上添一自环也不会改变记录。
译读 Totalität der Akzidenzen 暂译“偶性的总体”，同页 Manifestation 译“显现”。这里用有过渡的记录检验一种静态读法。
留白 样态和可观察记录的取法有意很强。没有从原文推出离散时间、充分观测、无记忆的转移律，也没有把过程直接命名为实体。
-/
namespace LL3M41
variables {X : Type}

def run (I : X → Prop) (R : X → X → Prop) : X → list X → Prop
| x [] := I x
| x (y :: l) := R y x ∧ run y l

def seen (I : X → Prop) (R : X → X → Prop) (x : X) :=
  ∃ l, run I R x l

def included (I J : X → Prop) (R S : X → X → Prop) :=
  ∀ x l, run I R x l → run J S x l

-- 全部记录的包含关系恰好检验开端与可达处的一步。
theorem records (I J : X → Prop) (R S : X → X → Prop) :
  included I J R S ↔ (∀ x, I x → J x) ∧
    (∀ x y, seen I R x → R x y → S x y) :=
begin
  split,
  { intro h, split,
    { intros x i, exact h x [] i },
    { intros x y seenx e, cases seenx with l p,
      exact (h y (x :: l) ⟨e, p⟩).1 } },
  { intro a, cases a with starts steps,
    intros x l, revert x,
    induction l with y l ih,
    { exact starts },
    { intros x p, exact ⟨steps y x ⟨l, p.2⟩ p.1, ih y p.2⟩ } }
end

-- 若记录逐条相同，就能复原可达部分的过渡，且无需事先给出可达集合相等的证明。
theorem reconstruct (I J : X → Prop) (R S : X → X → Prop)
    (h : ∀ x l, run I R x l ↔ run J S x l) :
    (∀ x, I x ↔ J x) ∧ (∀ x y, seen I R x → (R x y ↔ S x y)) :=
begin
  have a := (records I J R S).mp (λ x l, (h x l).mp),
  have b := (records J I S R).mp (λ x l, (h x l).mpr),
  refine ⟨λ x, h x [], _⟩,
  intros x y p, cases p with l q,
  exact ⟨a.2 x y ⟨l, q⟩, b.2 x y ⟨l, (h x l).mp q⟩⟩
end

def stay (x y : ℕ) := y = x
def advance (x y : ℕ) := y = x + 1
def anywhere (_ : ℕ) := true

-- 样态表在逐项相同的同时可以漏掉两套过程的差别。
theorem same_inventory :
    (∀ x, seen anywhere stay x ↔ seen anywhere advance x) ∧
    run anywhere advance 1 [0] ∧ ¬ run anywhere stay 1 [0] :=
⟨λ x, ⟨λ _, ⟨[], trivial⟩, λ _, ⟨[], trivial⟩⟩,
  ⟨rfl, trivial⟩, λ p, nat.succ_ne_zero 0 p.1⟩

def zero (x : ℕ) := x = 0
def none_here (_ _ : ℕ) := false
def only_one (x y : ℕ) := x = 1 ∧ y = 1

-- 反过来，每一条记录都相同也容许不可达处的过渡不同。
theorem invisible :
    (∀ x l, run zero none_here x l ↔ run zero only_one x l) ∧
    only_one 1 1 ∧ ¬ none_here 1 1 :=
begin
  have z : ∀ x l, run zero only_one x l → x = 0,
  { intros x l, revert x, induction l with y l ih,
    { exact λ _ h, h },
    { intros x p, exact false.elim
        (nat.succ_ne_zero 0 (p.1.1.symm.trans (ih y p.2))) } },
  refine ⟨_, ⟨rfl, rfl⟩, λ f, f⟩,
  intros x l, cases l with y l,
  { exact iff.rfl },
  { exact ⟨λ h, false.elim h.1, λ p, false.elim
        (nat.succ_ne_zero 0 (p.1.1.symm.trans (z y l p.2)))⟩ }
end
end LL3M41

/-
LL3-M42 | 结果在给定作用中是必要的，能否换背景或倒查唯一原因
局部 1115
边界 1109
对读 1075 1123
复查 1117
论题 §153 的限定语“通过作用的过程”允许分辨三问。这个过程产生什么，换背景仍产生什么，观察所得能否排除别的来源？
解释 R a b y 表示在背景 b 内施行 a 可产出 y。固定过程至少可实现一种结果，且其所有结果都具有性质 P，才把 P 叫作该过程所必致。反查来源的范围另由可能充当来源的类型 A 给出。
结论 当原过程有产出，一切所必致的性质都能移到另一背景，恰要求新过程有产出且不增加结果。某来源的每个可能产出都能鉴别它，恰要求存在一个该来源必致而其余来源均不能产出的特征，前提仍是实际有产出。
见证 雨落在敞露物体上必致湿，遮挡下却不保证。另有洒水也能致湿时，“湿”这个观察无法识别唯一来源。若把观察扩为来源有标记的水，仍须先保证读得出标记。
译读 notwendig 暂取相对于指定作用过程的必致。Regen、Nässe 和 Wasser 分别译雨、湿、水。原例说同一现存的水在两端的形式差异。模型只问由结果判定和反查的条件。
留白 关系 R 所允许的产出须另有根据。区分内外不自动生成有方向的作用律。这里不把水的同一改写成分子追踪，也未从观察反推干预、自因或唯一起源。
-/
namespace LL3M42
variables {A B Y : Type} (R : A → B → Y → Prop)

def yields (a : A) (b : B) (P : Y → Prop) :=
  (∃ y, R a b y) ∧ ∀ y, R a b y → P y

-- 列出可设想的内外两端还不能保证它们之间有任何实际产出。
theorem blocked (a : A) (b : B) (P : Y → Prop) (h : ∀ y, ¬ R a b y) :
    ¬ yields R a b P :=
begin
  intro g, cases g.1 with y p, exact h y p
end

-- 同一作用换背景时，保留一切必致的结果性质的必要充分条件。
theorem transport (a : A) (b c : B) (h : ∃ y, R a b y) :
    (∀ P, yields R a b P → yields R a c P) ↔
    (∃ y, R a c y) ∧ (∀ y, R a c y → R a b y) :=
⟨λ t, t (R a b) ⟨h, λ _ e, e⟩, λ r P p, ⟨r.1, λ y e, p.2 y (r.2 y e)⟩⟩

def identifiable (a : A) (b : B) :=
  ∀ y d, R a b y → R d b y → d = a

-- 无须事先指定鉴别特征。若能对结果反查唯一来源，可直接取该来源所有可能产出为特征。
theorem separation (a : A) (b : B) (h : ∃ y, R a b y) :
    identifiable R a b ↔
    ∃ P, yields R a b P ∧ ∀ d y, R d b y → P y → d = a :=
begin
  split,
  { intro t, exact ⟨R a b, ⟨h, λ _ e, e⟩, λ d y e q, t y d q e⟩ },
  { intro t, cases t with P g,
    exact λ y d e q, g.2 d y q (g.1.2 y e) }
end

inductive input
| rain | sprinkler
open input
inductive place
| exposed | covered
open place
inductive condition
| wet | dry
open condition

def output : input → place → condition
| rain covered := dry
| _ _ := wet

def process (i : input) (b : place) (y : condition) := y = output i b

-- 固定过程的必致性与更换背景后的失败能同时出现。
theorem different_setting :
    yields process rain exposed (λ y, y = wet) ∧
    ¬ yields process rain covered (λ y, y = wet) :=
begin
  refine ⟨⟨⟨wet, rfl⟩, λ _ h, h⟩, _⟩,
  intro p, have q : dry = wet := p.2 dry rfl, cases q
end

-- 原背景里的湿也可来自洒水。这个反例不需要改变背景。
theorem same_observation : ¬ identifiable process rain exposed :=
begin
  intro h, have e : sprinkler = rain := h wet sprinkler rfl rfl, cases e
end

-- 若观察本身保留可读的来源标记，结论依赖的正是这条识别条件。
theorem with_label (f : Y → A) (b : B) (h : ∀ d y, R d b y → f y = d) :
    ∀ a, identifiable R a b :=
λ a y d e q, (h d y q).symm.trans (h a y e)
end LL3M42

/-
LL3-M43 | 直线弯回以后，哪些步骤仍可能通向外部
局部 -
边界 1125
对读 1139
复查 1123 1131 1135
论题 §154 的相互作用怎样既截断直线外推又容纳继续作用？要严分同一对两端交换作用角色、所有从此出发的步骤都不离开这个联系、两个端点相同。
解释 R x y 记 x 对 y 一次作用，下一次容许受作用者成为施动者。reach 是零次或有限次的接续。back 表示从起点可到的任一点都能回到起点。这里说的能回去只要求存在回程。
结论 可达范围内每一步都能经若干步返回它的出发点，当且仅当 back 成立。在此条件下，任意两个可达点都能彼此到达。任一对端点互相反作用时，已有任意多轮的一往一返，即使端点不同。
见证 甲与乙相互作用，但乙还可作用于不再回应的丙。这个系统既能甲乙轮换任意多轮，又有无法回到甲的路径。即使只保留甲乙两条箭头也不要求甲和乙是同一个点。
译读 Zurückbiegen 在这里按“弯回”读。§154 注末明说所区分的是环节。用同一端先受后施捕捉角色转换，不把每一次出现都当成新的原因种类。
留白 端点仍是模型里的对象，作用过程只有方向，未包含原文所谓设定和扬弃的全部作用。双向可达也没有把不同对象消解为一个实体，更没有保证实际每次都会走上回程。
-/
namespace LL3M43
variables {X : Type} (R : X → X → Prop)
inductive reach : X → X → Prop
| here (x) : reach x x
| further {x y z} : reach x y → R y z → reach x z

-- 两段作用可以在共同端点接续。
theorem join {x y z : X} (p : reach R x y) (q : reach R y z) : reach R x z :=
begin
  induction q with a a b c u v ih,
  { exact p },
  { exact reach.further (ih p) v }
end

def back (x : X) := ∀ y, reach R x y → reach R y x

-- 检查可达范围内每条新边的回程，就能判定所有可达点能否回到开端。
theorem criterion (x : X) :
    back R x ↔ ∀ y z, reach R x y → R y z → reach R z y :=
begin
  split,
  { intros h y z p q, exact join R (h z (reach.further p q)) p },
  { intros h y p,
    induction p with a a b c u v ih,
    { exact reach.here _ },
    { exact join R (h b c u v) (ih h) } }
end

-- 每个可达点都能回到开端时，可达点之间也都能互达。
theorem common_region {x : X} (h : back R x) (y z : X)
    (p : reach R x y) (q : reach R x z) : reach R y z ∧ reach R z y :=
⟨join R (h y p) q, join R (h z q) p⟩

inductive walk : X → X → ℕ → Prop
| nil (x) : walk x x 0
| more {x y z n} : walk x y n → R y z → walk x z (n + 1)

-- 只用两条相向的边便能产生任意多轮的接续。
theorem repeat_pair {x y : X} (p : R x y) (q : R y x) :
    ∀ n : ℕ, walk R x x (n + n) :=
begin
  intro n, induction n with k ih,
  { exact walk.nil x },
  { rw [nat.succ_add], exact walk.more (walk.more ih p) q }
end

inductive site
| a | b | c
open site

inductive act : site → site → Prop
| ab : act a b
| ba : act b a
| bc : act b c

-- 这一对可以反复交换角色，另有一条边使整个可达范围不能回返。
theorem outward :
    a ≠ b ∧ act a b ∧ act b a ∧ (∀ n : ℕ, walk act a a (n + n)) ∧ ¬ back act a :=
begin
  refine ⟨_, act.ab, act.ba, repeat_pair act act.ab act.ba, _⟩,
  { intro e, cases e },
  { have fixed : ∀ x y, reach act x y → x = c → y = c,
    { intros x y p, induction p with d d e f g k ih,
      { exact λ h, h },
      { intro eqc, have edge : act c f := (ih eqc) ▸ k, cases edge } },
    intro h,
    have u := h c (reach.further (reach.further (reach.here a) act.ab) act.bc),
    have bad := fixed c a u rfl, cases bad }
end
end LL3M43

/-
LL3-M44 | 与他者相接，同时能由自己的规定继续
局部 -
边界 1139 1153
对读 1125 1131 1135 1149
复查 1143
论题 §§157–159 把区分、独立和自身关系放在一起。试验一种很强的读法，若某一规定在与他者作用时仍循自己的法则，是否只要当前换个他者也不改变下一步即可？
解释 S 是参与作用的具体状态，E 是另一端可有的状态，F 是作用后的变化，q 抽取被研究的自身规定。问是否有一个只用这个规定就能给出它下一值的函数。为构造出函数，给每个 q 值一个代表，也给出一个可能的对方。
结论 能够构成这个函数，恰要求任何同一规定的两个具体状态，在各自任取的对方下仍得到相同的规定。它随后逐步支配任意有限次接续，且在每个有代表的值上唯一。单看同一个具体状态对当前对方是否敏感会漏掉隐藏的差别。
见证 一个装置把藏在第二格的值移到第一格，把对方的值存入第二格。第一格下一值与当前对方无关，两步后却取决于它。另一个装置翻转第一格并记住对方，整个装置仍受影响，第一格已有自己的递推式。
译读 bei sich selbst bleibende 暂译“仍在自身之内”。这里把“自己的”部分试读成能够内在规定后继。此读法与原段所谓在对方中具有自己的设定尚有距离。
留白 自主递推既非原书对 Freiheit 的定义，也未被证明是自由的必要条件。不同的作用模式可能同样有规律，固定了 q 也可能预先排除了相关差异。这里没有从自律的函数推出主体或意志。
-/
namespace LL3M44
variables {S E A : Type} (F : S → E → S) (q : S → A)

def rule (g : A → A) := ∀ x e, q (F x e) = g (q x)
def invariant := ∀ x y e d, q x = q y → q (F x e) = q (F y d)

-- 不用选择公理。代表和任一对方作为显式输入给出。
theorem exactly (r : A → S) (section_q : ∀ a, q (r a) = a) (d : E) :
    (∃ g, rule F q g) ↔ invariant F q :=
begin
  split,
  { intro h, cases h with g t, intros x y e f eqn,
    exact (t x e).trans ((congr_arg g eqn).trans (t y f).symm) },
  { intro h, exact ⟨λ a, q (F (r a) d), λ x e, h x (r (q x)) e d (section_q (q x)).symm⟩ }
end

-- 两个候选递推式在所有可实现的值上必须逐点相合。
theorem unique_on_image (d : E) (g h : A → A) (a : rule F q g) (b : rule F q h)
    (x : S) : g (q x) = h (q x) := (a x d).symm.trans (b x d)

def run : S → list E → S
| s [] := s
| s (e :: es) := run (F s e) es

def steps (g : A → A) : A → ℕ → A
| a 0 := a
| a (n+1) := steps (g a) n

-- 一步相合后，任意长的相互作用在所选规定上都只须知道经过几步。
theorem iterated (g : A → A) (h : rule F q g) :
    ∀ s l, q (run F s l) = steps g (q s) l.length :=
begin
  intros s l, revert s,
  induction l with e es ih,
  { exact λ s, rfl },
  { intro s, change q (run F (F s e) es) = steps g (g (q s)) es.length,
    exact (ih (F s e)).trans (congr_arg (λ z, steps g z es.length) (h s e)) }
end

def shift (s : bool × bool) (e : bool) := (s.2,e)
def first (s : bool × bool) := s.1

-- 当前换对方不改变可见的下一值，仍会留下两步后可见的差别。
theorem delayed :
    (∀ s u v, first (shift s u) = first (shift s v)) ∧
    first (run shift (ff,ff) [tt,ff]) ≠ first (run shift (ff,ff) [ff,ff]) ∧
    ¬ ∃ g, rule shift first g :=
begin
  refine ⟨λ _ _ _, rfl, _, _⟩,
  { change tt ≠ ff, intro h, cases h },
  { intro h, cases h with g t,
    have b : tt = ff := (t (ff,tt) ff).trans (t (ff,ff) ff).symm, cases b }
end

def coupled (s : bool × bool) (e : bool) := (bnot s.1,e)

-- 对方仍改变具体状态，同时第一格完全按本身的值翻转。
theorem preserved :
    rule coupled first bnot ∧ ∀ s, coupled s ff ≠ coupled s tt :=
begin
  refine ⟨λ _ _, rfl, _⟩,
  intros s h, have bad : ff = tt := congr_arg prod.snd h, cases bad
end
end LL3M44

/-
LL3-M45 | 从开端发展与回过来作根据
局部 -
边界 1151
对读 823 1139 1147 1153
复查 1149
论题 §159 一面由有发展出概念，一面说有和本质回到作为两者根据的概念中。即便规定这两个方向严格配合，开端作为环节得到保留，有没有理由认为往返后就与开端完全一样？
解释 两个偏序都按所含规定由少到多排序。f 从开端一侧向结果一侧展开，g 从结果读回它所含的开端规定。试加伴随条件，展开项 f x 不超过结果 y，当且仅当开端 x 不超过读回项 g y。
结论 伴随条件给出开端被保留、结果的再展开不越出原结果，还给出展开后再读回再展开不变。每个开端在往返后原样返回，恰要求展开反映原来的次序，即展开后能比较就能反推展开前也如此。
见证 两边用自然数，展开时减一且最低为零，反读时加一。相配条件成立，0 与 1 展开后却并为同一项。0 经往返增为 1，再次往返才不变。
译读 Grund 在两方向都出现，这里暂译“根据”。als ein Moment 指作为一个环节。Sein 在这组对读中译“有”，不以某个对象实际存在来替换有作为概念中的贫乏规定。
留白 排序及伴随条件都是外加的可检验假说。它们未证明原文的过渡或真理关系。数量例子只测次序和往返，没有拿数字大小解释完善程度。
-/
namespace LL3M45
variables {A B : Type} [partial_order A] [partial_order B]
variables (f : A → B) (g : B → A)

def paired := ∀ a b, f a ≤ b ↔ a ≤ g b

-- 若按伴随读两方向，开端必包含于回读，回读的再展开也不越出结果。
theorem bounds (h : paired f g) :
    (∀ a, a ≤ g (f a)) ∧ (∀ b, f (g b) ≤ b) :=
⟨λ a, (h a (f a)).mp (le_refl _), λ b, (h (g b) b).mpr (le_refl _)⟩

-- 两个方向都保留相应次序。
theorem order (h : paired f g) :
    (∀ x y, x ≤ y → f x ≤ f y) ∧ (∀ u v, u ≤ v → g u ≤ g v) :=
⟨λ x y k, (h x (f y)).mpr (le_trans k ((bounds f g h).1 y)),
  λ u v k, (h (g u) v).mp (le_trans ((bounds f g h).2 u) k)⟩

-- 两侧的三步等式分别在已经展开和已经读回的项上成立。
theorem triangle (h : paired f g) :
    (∀ a, f (g (f a)) = f a) ∧ (∀ b, g (f (g b)) = g b) :=
begin
  cases bounds f g h with p q,
  cases order f g h with i j,
  exact ⟨λ a, le_antisymm (q _) (i _ _ (p a)),
    λ b, le_antisymm (j _ _ (q b)) (p _)⟩
end

-- 若要求对任意开端往返如一，展开还须反映开端之间的次序。
theorem reflection (h : paired f g) :
    (∀ a, g (f a) = a) ↔ (∀ x y, f x ≤ f y → x ≤ y) :=
begin
  split,
  { intros e x y k, have u := (h x (f y)).mp k, rw [e y] at u, exact u },
  { intros i a, exact le_antisymm (i _ _ ((bounds f g h).2 (f a))) ((bounds f g h).1 a) }
end

def drop : ℕ → ℕ
| 0 := 0
| (n+1) := n

-- 相配的两方向可以使开端往返后严格增加，第二次往返才保持不变。
theorem gained :
    paired drop nat.succ ∧ drop 0 = drop 1 ∧
    0 < nat.succ (drop 0) ∧ nat.succ (drop (nat.succ (drop 0))) = nat.succ (drop 0) :=
begin
  refine ⟨_, rfl, nat.zero_lt_succ _, rfl⟩,
  intros a b, cases a with n,
  { exact ⟨λ _, nat.zero_le _, λ _, nat.zero_le _⟩ },
  { exact ⟨nat.succ_le_succ, nat.le_of_succ_le_succ⟩ }
end
end LL3M45

/-
LL3-M46 | 各环节都含全体，逐对相配是否已足够
局部 -
边界 1165 1191
对读 1173 1183 1185 1197
复查 1161 1189
论题 §164 限定了普遍、特殊、个别同前一套三项所作的类比。若把每个环节中都含另外两个加强为从每一端的完整规定都能一致地重建其余两端，三次各自可逆的转换会自动相合吗？
解释 A、B、E 是三种有别的记录。f、g、h 记录依次读出的规则。whole 要求同一组三项同时满足三条规则。each 要求每端每个登记值都能成为某个整体的该项。假设的函数性已经比仅仅不相分离强。
结论 各端都能进入整体，恰要求从第一端读一周复原，并且前两条读出规则都覆盖它们各自的目标。由此每个读出规则都有逆，固定任意一端后另外两端唯一。逐对可逆反过来不够。
见证 三端都用两个记号，前两条规则照录，第三条交换两个记号。每一条都可逆，却没有一个完整的三项组。若前两条都交换、第三条照录，则每端可还原整体，三项却不须用同一记号。
译读 Allgemeinheit、Besonderheit、Einzelheit 依次译作普遍性、特殊性、个别性。Ungetrenntheit 取“不相分离”。这里的读出顺序用来检查相合，不代表三者的时间顺序。
留白 规定每端均能独立读全，可能反而弱化了只能与其他环节一道把握的要求。模型检查这种“含有”的确定性读法，不把个别理解为普通孤立对象，也未推出概念发展的必然性。
-/
namespace LL3M46
variables {A B E : Type} (f : A → B) (g : B → E) (h : E → A)

def whole (a : A) (b : B) (e : E) := f a = b ∧ g b = e ∧ h e = a
def each :=
  (∀ a, ∃ b e, whole f g h a b e) ∧
  (∀ b, ∃ e a, whole f g h a b e) ∧
  (∀ e, ∃ a b, whole f g h a b e)

-- 分别读一周的三条恒等式与三端各可进入整体等价。
theorem cycles : each f g h ↔
    (∀ a, h (g (f a)) = a) ∧ (∀ b, f (h (g b)) = b) ∧ (∀ e, g (f (h e)) = e) :=
begin
  split,
  { intro t, refine ⟨_, _, _⟩,
    { intro a, cases t.1 a with b u, cases u with e p,
      rw [p.1, p.2.1, p.2.2] },
    { intro b, cases t.2.1 b with e u, cases u with a p,
      rw [p.2.1, p.2.2, p.1] },
    { intro e, cases t.2.2 e with a u, cases u with b p,
      rw [p.2.2, p.1, p.2.1] } },
  { intro t, exact ⟨λ a, ⟨f a, g (f a), rfl, rfl, t.1 a⟩,
      λ b, ⟨g b, h (g b), t.2.1 b, rfl, rfl⟩,
      λ e, ⟨h e, f (h e), rfl, t.2.2 e, rfl⟩⟩ }
end

-- 可以只检验一侧的往返，但须另外保证后两端的登记值都能读到。
theorem one_cycle : each f g h ↔
    (∀ a, h (g (f a)) = a) ∧ (∀ b, ∃ a, f a = b) ∧ (∀ e, ∃ b, g b = e) :=
begin
  refine (cycles f g h).trans _, split,
  { intro p, exact ⟨p.1, λ b, ⟨h (g b), p.2.1 b⟩, λ e, ⟨f (h e), p.2.2 e⟩⟩ },
  { intro p, refine ⟨p.1, _, _⟩,
    { intro b, cases p.2.1 b with a t, rw [← t, p.1 a] },
    { intro e, cases p.2.2 e with b t, cases p.2.1 b with a u,
      rw [← t, ← u, p.1 a] } }
end

-- 无论先固定哪一端，若两组都满足整体条件，另两端随即相合。
theorem determined (a a' : A) (b b' : B) (e e' : E)
    (s : whole f g h a b e) (t : whole f g h a' b' e')
    (k : a = a' ∨ b = b' ∨ e = e') : a = a' ∧ b = b' ∧ e = e' :=
begin
  have u : a = a' → b = b' := λ d, s.1.symm.trans ((congr_arg f d).trans t.1),
  have v : b = b' → e = e' := λ d, s.2.1.symm.trans ((congr_arg g d).trans t.2.1),
  have w : e = e' → a = a' := λ d, s.2.2.symm.trans ((congr_arg h d).trans t.2.2),
  cases k with x y,
  { exact ⟨x, u x, v (u x)⟩ },
  cases y with d d,
  { exact ⟨w (v d), d, v d⟩ },
  { exact ⟨w d, u (w d), d⟩ }
end

def reversible {X Y : Type} (r : X → Y) := ∃ s : Y → X,
    (∀ x, s (r x) = x) ∧ (∀ y, r (s y) = y)

-- 从任何一端出发均相合，可给出每一条规则的明确逆操作。
theorem inverses (t : each f g h) : reversible f ∧ reversible g ∧ reversible h :=
begin
  have k := (cycles f g h).mp t,
  exact ⟨⟨λ b, h (g b), k.1, k.2.1⟩, ⟨λ e, f (h e), k.2.1, k.2.2⟩,
    ⟨λ a, g (f a), k.2.2, k.1⟩⟩
end

-- 每一对可逆仍可没有任何一致的整体。
theorem incompatible :
    reversible (@id bool) ∧ reversible bnot ∧
    ¬ ∃ a b e, whole id id bnot a b e :=
begin
  have twice : ∀ x : bool, bnot (bnot x) = x := by intro x; cases x; refl,
  refine ⟨⟨id, λ _, rfl, λ _, rfl⟩, ⟨bnot, twice, twice⟩, _⟩,
  intro t, cases t with a t, cases t with b t, cases t with e p,
  have eqn : a = e := p.1.trans p.2.1,
  have bad : bnot e = e := p.2.2.trans eqn, cases e; cases bad
end

-- 三条规则相合可保留端点所用记号的差别。
theorem compatible :
    each bnot bnot id ∧ whole bnot bnot id tt ff tt ∧ tt ≠ ff :=
begin
  have twice : ∀ x : bool, bnot (bnot x) = x := by intro x; cases x; refl,
  refine ⟨(cycles _ _ _).mpr ⟨twice, twice, twice⟩, ⟨rfl, rfl, rfl⟩, _⟩,
  intro eqn, cases eqn
end
end LL3M46

/-
LL3-M47 | 主词与谓词何以都比对方广
局部 1233
边界 -
对读 1197 1205 1207 1211 1215 1237
复查 1209 1225 1231
论题 §170 两段都用 weiter。先从主词还有多种规定说，后从谓词可适用于别的主词说。这两种“广”能否同时成立？某一规定相同会不会使所有规定相同？
解释 X 是主项所指，F 是可述谓的规定，R x p 记 p 适用于 x。主项更丰富按另有一个规定读，谓项更广按另有一个实例读。再独立询问，共有一个规定的任意两个对象能否互换其余规定。
结论 两个方向分别是某行和某列有额外记录，互不蕴涵。共有一项即共有全部，恰要求每个已有三个角成立的关系矩形都补齐第四个角。这也恰好等价于任何有共同实例的两个谓词外延相同。
见证 两个对象、两项规定，除右下角外其余三格均成立。在左上角主项更丰富，谓项也更广，但同谓项下两对象不能互换另一项。其余两个已成立的角分别只满足一种“广”。
译读 Inhalt 暂译“内容”，weiter 在两句都译“更广”，分别注明规定数与适用范围。系词 ist 暂以述谓关系试读，同一限于这一个具体内容。
留白 用另一个现实实例来落实适用范围更广是较强的读法。“不管这个主词是否存在”也可能说不依赖当前实例。此处没有把谓述化作主谓的严格等号，也没有由矩形条件推出判断的客观性。
-/
namespace LL3M47
variables {X F : Type} (R : X → F → Prop)

def rich (x : X) (p : F) := R x p ∧ ∃ q, q ≠ p ∧ R x q
def broad (x : X) (p : F) := R x p ∧ ∃ y, y ≠ x ∧ R y p

-- 在已有述谓下，主词的规定严格超出单项，恰指有另一项。
theorem more_content (x : X) (p : F) :
    rich R x p ↔ (∀ q, q = p → R x q) ∧ (∃ q, R x q ∧ q ≠ p) :=
begin
  split,
  { intro h, cases h.2 with q s, exact ⟨λ t e, e.symm ▸ h.1, q, s.2, s.1⟩ },
  { intro h, cases h.2 with q s, exact ⟨h.1 p rfl, q, s.2, s.1⟩ }
end

-- 外延严格超出当前一个对象，检验的是另一个方向。
theorem more_objects (x : X) (p : F) :
    broad R x p ↔ (∀ y, y = x → R y p) ∧ (∃ y, R y p ∧ y ≠ x) :=
begin
  split,
  { intro h, cases h.2 with y s, exact ⟨λ t e, e.symm ▸ h.1, y, s.2, s.1⟩ },
  { intro h, cases h.2 with y s, exact ⟨h.1 x rfl, y, s.2, s.1⟩ }
end

def corner := ∀ x y p q, R x p → R y p → R x q → R y q
def rows := ∀ x y p, R x p → R y p → ∀ q, R x q ↔ R y q
def columns := ∀ p q x, R x p → R x q → ∀ y, R y p ↔ R y q

-- 由共有一项到整体可换，行列两方向都要求补齐三角已有的矩形。
theorem interchange : (rows R ↔ corner R) ∧ (columns R ↔ corner R) :=
⟨⟨λ h x y p q a b, (h x y p a b q).mp,
    λ k x y p a b q, ⟨k x y p q a b, k y x p q b a⟩⟩,
  ⟨λ h x y p q a b c, (h p q x a c y).mp b,
    λ k p q x a c y, ⟨λ b, k x y p q a b c, λ d, k x y q p c d a⟩⟩⟩

inductive object
| rose | cloth
inductive feature
| red | scented
open object feature
inductive record : object → feature → Prop
| rr : record rose red
| rs : record rose scented
| cr : record cloth red
open record

-- 三个成立位置中，一处两种广度兼有，一处仅有内涵上的广度，一处仅有外延上的广度。
theorem separable :
    (rich record rose red ∧ broad record rose red) ∧
    (rich record rose scented ∧ ¬ broad record rose scented) ∧
    (broad record cloth red ∧ ¬ rich record cloth red) ∧ ¬ corner record :=
begin
  have d : rose ≠ cloth := by intro h; cases h,
  have e : red ≠ scented := by intro h; cases h,
  refine ⟨⟨⟨rr, scented, ne.symm e, rs⟩, ⟨rr, cloth, ne.symm d, cr⟩⟩,
    ⟨⟨rs, red, e, rr⟩, _⟩, ⟨⟨cr, rose, d, rr⟩, _⟩, _⟩,
  { intro h, cases h.2 with y p, cases p with u v, cases v, exact u rfl },
  { intro h, cases h.2 with q p, cases p with u v, cases v, exact u rfl },
  { intro h, have c := h _ _ _ _ rr cr rs, cases c }
end
end LL3M47

/-
LL3-M48 | 这所房屋好不好，性状与尺度能否合并
局部 1293
边界 1305
对读 1237 1281
复查 1295 1301
论题 §§178–180 以个别的性状是否合乎普遍规定来评判，并以房屋为例。若同样的性状在不同用途下可有不同评价，何时只读性状便足够？§179 的缺文与两种补读见 LL3-T179。
解释 对象 x 有性状 q x 和所属种类 k x，A t b 表示按种类 t 的尺度认可性状 b。评价按二者是否相符给出。另问有没有一个只读 b 的判断，能在给定对象域上同意每一项评价。
结论 可省略种类，当且仅当同一性状在实际出现的各类中评价一致。若每种性状和种类的组合都有实例，充要条件加强成所有尺度对任一性状都等价。若把对照两项写成同一项，又规定相合自反，就根本不会有不合的个案。
见证 同样透光，对要求采光的房间和要求避光的房间可作相反评价。若记录只收了采光要求的亮房与避光要求的暗房，样本中可以完全省略尺度，换到其他组合就会出错。
译读 Beschaffenheit 取“性状”，Bestimmung 在谈所属类与目的处取“规定或用途”。1830 年第 176 页的残词不能只凭形式结果补定。即便采用后出印本的第二个“性状”，也可区分实有性状与属的规定。
留白 采光和避光为另造的单项测试，不是房屋好坏的充分尺度。模型给定 A，未证明任一尺度正当，也没有把概念的普遍性简化成统计频率。
-/
namespace LL3M48
variables {X K B : Type} (k : X → K) (q : X → B) (A : K → B → Prop)

def plain := ∃ P : B → Prop, ∀ x, P (q x) ↔ A (k x) (q x)

-- 只能在实际相遇的种类与性状上要求一致。没有同时取代表的选择步骤。
theorem realised :
    plain k q A ↔ ∀ x y, q x = q y → (A (k x) (q x) ↔ A (k y) (q y)) :=
begin
  split,
  { intro t, cases t with P r, intros x y e,
    have u := r x, have v := r y, exact u.symm.trans
      ((show P (q x) ↔ P (q y), by rw [e]).trans v) },
  { intro t, refine ⟨λ b, ∃ y, q y = b ∧ A (k y) (q y), _⟩,
    intro x, split,
    { intro a, cases a with y p, exact (t y x p.1).mp p.2 },
    { exact λ h, ⟨x, rfl, h⟩ } }
end

-- 所有交叉情形都有实例时，能省略种类才意味着不同尺度对任意性状都相合。
theorem all_pairs (complete : ∀ t b, ∃ x, k x = t ∧ q x = b) :
    plain k q A ↔ ∀ t u b, A t b ↔ A u b :=
begin
  refine (realised k q A).trans _, split,
  { intros h t u b,
    cases complete t b with x p, cases complete u b with y r,
    have d := h x y (p.2.trans r.2.symm),
    rw [p.1, p.2, r.1, r.2] at d, exact d },
  { intros h x y e, rw [e], exact h _ _ _ }
end

-- 让同一个值同时充当要求和实况，再加自反性，将取消不合的可能。
theorem collapse (test : B → B → Prop) (refl : ∀ b, test b b) :
    ¬ ∃ x, ¬ test (q x) (q x) :=
begin
  intro h, cases h with x u, exact u (refl (q x))
end

inductive use
| daylight | darkness
open use

def fits : use → bool → Prop
| daylight b := b = tt
| darkness b := b = ff

def purpose : bool → use
| tt := daylight
| ff := darkness

-- 只记录两个恰合的组合，会误以为可以处处省去尺度。
theorem selective :
    plain purpose id fits ∧ ¬ (∀ t u b, fits t b ↔ fits u b) :=
begin
  split,
  { refine ⟨λ _, true, _⟩, intro x, cases x;
      exact ⟨λ _, rfl, λ _, trivial⟩ },
  { intro h, have bad : tt = ff := (h daylight darkness tt).mp rfl, cases bad }
end

-- 补入交叉组合后，同一性状不足以决定评价。
theorem crossed :
    ¬ plain (@prod.fst use bool) prod.snd fits :=
begin
  intro t,
  have e := (realised (@prod.fst use bool) prod.snd fits).mp t
    (daylight, tt) (darkness, tt) rfl,
  have bad : tt = ff := e.mp rfl, cases bad
end
end LL3M48

/-
LL3-M49 | 一个有内容的中项能从哪些规定中选出
局部 1305
边界 1237
对读 1197 1281 1293 1313 1317 1329
复查 1199 1301
论题 §171 要求充实系词，§180 又说性状是中介根据。若可用的性状须预先登记，何时能只用其中几项的合取，得到主项、这个中项、目标谓项之间的两个可靠前提？
解释 S 标出须涵盖的主项，T 是目标谓项，R x i 记对象 x 有第 i 项性状。中项是一份有限清单，同时有表上各性状才通过。规定清单须覆盖 S，且凡通过者都满足 T。除非另行登记，不能直接把 T 填回清单。
结论 T 和各项性状可判且反例可列在一份有限表中时，所求清单存在，恰要求每个不满足 T 的对象都缺一项 S 的共有性状。构造的清单不长于反例表。没有一个性状能排除所有反例也可能有一份成功的合取。
见证 保留一个样本，另有一批应排除者。第 i 个性状恰排除第 i 个反例。在这族例子中每一个编号都必须入表，两名反例确实需要两项。若反例按自然数编号，虽可逐一排除，却没有任何有限中项。
译读 inhaltsvolle Kopula 译“有内容的系词”，vermittelnder Grund 译“中介根据”。这里要求中间判断有独立给定的词汇来源，另给出在此限制下何时能找到它。
留白 正文没有把中项限定成性状合取。§165 还明确批评从外部拣选标记。即使一份清单恰好判别正确，也未确立其中每一项都是事物自己的本质根据。空表在 T 普遍成立时可行，应另审其说明力。
-/
namespace LL3M49
variables {X I : Type} (S T : X → Prop) (R : X → I → Prop)

def passes (x : X) : list I → Prop
| [] := true
| (i :: l) := R x i ∧ passes l

def middle (l : list I) :=
  (∀ x, S x → passes R x l) ∧ (∀ x, passes R x l → T x)

def separated := ∀ y, ¬ T y → ∃ i, (∀ x, S x → R x i) ∧ ¬ R y i

-- 给出成功的清单，每个反例必被某一条共同性状排除。
theorem witness (dec : ∀ x i, R x i ∨ ¬ R x i)
    (l : list I) (incl : ∀ x, S x → passes R x l) (y : X) (h : ¬ passes R y l) :
    ∃ i, (∀ x, S x → R x i) ∧ ¬ R y i :=
begin
  induction l with i l ih,
  { exact false.elim (h trivial) },
  { cases dec y i with yes no,
    { exact ih (λ x p, (incl x p).2) (λ q, h ⟨yes,q⟩) },
    { exact ⟨i, λ x p, (incl x p).1, no⟩ } }
end

-- 逐个排除列出的反例，构造的中项至多用表长那么多性状。表里可有重复或无须排除者。
theorem construct (dec : ∀ y, T y ∨ ¬ T y) (sep : separated S T R) (bad : list X) :
    ∃ l : list I, l.length ≤ bad.length ∧ (∀ x, S x → passes R x l) ∧
      ∀ x, x ∈ bad → passes R x l → T x :=
begin
  induction bad with y ys ih,
  { refine ⟨[], nat.le_refl 0, λ _ _, trivial, _⟩, intros x mem, cases mem },
  { cases ih with l p, cases dec y with yes no,
    { refine ⟨l, nat.le_trans p.1 (nat.le_succ _), p.2.1, _⟩,
      intros x j g, cases list.eq_or_mem_of_mem_cons j with eqn rest,
      { exact eqn.symm ▸ yes }, { exact p.2.2 x rest g } },
    { cases sep y no with i w,
      refine ⟨i :: l, nat.succ_le_succ p.1, λ x k, ⟨w.1 x k, p.2.1 x k⟩, _⟩,
      intros x j g, cases list.eq_or_mem_of_mem_cons j with eqn rest,
      { subst x, exact false.elim (w.2 g.1) }, { exact p.2.2 x rest g.2 } } }
end

-- 判据允许 S 和 T 不同，所求是两个可靠前提，无须让中项与目标谓项处处等价。
theorem criterion (td : ∀ y, T y ∨ ¬ T y) (rd : ∀ x i, R x i ∨ ¬ R x i)
    (bad : list X) (cover : ∀ y, ¬ T y → y ∈ bad) :
    (∃ l, middle S T R l) ↔ separated S T R :=
begin
  split,
  { intro g, cases g with l a, intros y h,
    exact witness S R rd l a.1 y (λ t, h (a.2 y t)) },
  { intro h, cases construct S T R td h bad with l a,
    refine ⟨l, a.2.1, _⟩, intros y w, cases td y with yes no,
    { exact yes }, { exact a.2.2 y (cover y no) w } }
end

def keep (x : option I) := x = none
def bar (x : option I) (i : I) := x ≠ some i

-- 第 i 项仅挡下第 i 个反例，逐个排除总可行。
theorem pointwise : separated (@keep I) keep bar :=
begin
  intros y h, cases y with i,
  { exact false.elim (h rfl) },
  { refine ⟨i, _, λ w, w rfl⟩, intros x k, unfold keep at k, subst x, intro e, cases e }
end

-- 在这族测试上，遗漏任何编号都意味着仍有反例通过。
theorem omission (i : I) (l : list I) :
    passes bar (some i) l ↔ i ∉ l :=
begin
  induction l with j l ih,
  { split, { intros _ h, cases h }, { exact λ _, trivial } },
  { split,
    { intros h m, cases list.eq_or_mem_of_mem_cons m with e p,
      { exact h.1 (congr_arg some e) }, { exact ih.mp h.2 p } },
    { intro h, refine ⟨_, ih.mpr (λ p, h (list.mem_cons_of_mem _ p))⟩,
      intro e, have k : i = j := option.some.inj e, subst i,
      exact h (list.mem_cons_self _ _) } }
end

-- 两个反例可以一一挡下，一个性状不行。
theorem two :
    middle keep keep bar [ff,tt] ∧ (∀ i : bool, ¬ middle keep keep bar [i]) :=
begin
  refine ⟨⟨_,_⟩,_⟩,
  { intros x p, unfold keep at p, subst x,
    refine ⟨_,_,trivial⟩; intro h; cases h },
  { intros x p, cases x with i, { exact rfl },
    cases i, { exact false.elim (p.1 rfl) }, { exact false.elim (p.2.1 rfl) } },
  { intros i h, have neq : bnot i ≠ i := by cases i; intro k; cases k,
    have k : some (bnot i) = none := h.2 _ ⟨λ e, neq (option.some.inj e), trivial⟩, cases k }
end

-- 自然数上有限表必漏项，故逐个能排除仍不够。
theorem infinite : ¬ ∃ l, middle (@keep ℕ) keep bar l :=
begin
  have bound : ∀ l : list ℕ, ∃ n, ∀ i, i ∈ l → i < n,
  { intro l, induction l with j l ih,
    { refine ⟨0, _⟩, intros i h, cases h },
    { cases ih with n h, refine ⟨(j+1)+n, _⟩, intros i m,
      cases list.eq_or_mem_of_mem_cons m with e p,
      { subst i, exact nat.le_add_right _ _ },
      { exact nat.lt_of_lt_of_le (h i p) (nat.le_add_left _ _) } } },
  intro z, cases z with l h, cases bound l with n p,
  have ok := (omission n l).mpr (λ m, nat.lt_irrefl n (p n m)),
  have bad : some n = none := h.2 _ ok, cases bad
end
end LL3M49

/-
LL3-M50 | 排除一个种以后，还能断定什么
局部 1281
边界 1599
对读 1373 1595
复查 1285 1383
论题 §177 的属既是诸种的范围，又在个别处有非此即彼的排斥性。旧版已检查从不属第一种到属于其余种。现在问反向何时可用，能否用这些推断检验任意多种的分划。
解释 G 为属，C x i 记 x 落入第 i 种。分划要求各个种不越出属，属内每项至少落入一种，每项不能属于不同的两种。另把每个种是否有实例单列。这里的分划允许空类。
结论 在属内，穷尽性保证排除一项后落在其余，但不给反向。在种名相等可判时，由落在别处反推不在此处恰要求属内互斥。若各项均不越界，且至少有一项可以检验属于与否，两方向同在恰好刻画分划。
见证 两个种都收下每个对象，排除后的推断仍成立，反向失败。另一分划把全部收在第一种，第二种始终空着，两方向仍成立。若连一个种名都没有，两方向对所有种的要求都空真。
译读 ausschließend 暂译“排他的”，Entweder-Oder 就单个归类说，Sowohl-Als 就诸种同属一范围说。§230 的外在分项另作比较。
留白 这里穷尽的是给定属中已有的对象。种名能否由属自身展开、空项是否应禁止、哪些性状是本质规定，都不由这两条推断决定。没有把分类规则当作必然判断的全部内容。
-/
namespace LL3M50
variables {X I : Type} (G : X → Prop) (C : X → I → Prop)

def within := ∀ x i, C x i → G x
def covers := ∀ x, G x → ∃ i, C x i
def alone := ∀ x i j, G x → C x i → C x j → i = j
def other (x : X) (i : I) := ∃ j, j ≠ i ∧ C x j
def forward := ∀ x i, G x → ¬ C x i → other C x i
def reverse := ∀ x i, G x → other C x i → ¬ C x i

-- 排除一项后仍有别处可归，只用到了覆盖。
theorem drop (h : covers G C) : forward G C :=
begin
  intros x i g n, cases h x g with j p,
  exact ⟨j, λ e, n (e ▸ p), p⟩
end

-- 有一项可逐个检验，排除规则本身就足以复原覆盖。
theorem recover (i : I) (d : ∀ x, C x i ∨ ¬ C x i) (h : forward G C) : covers G C :=
begin
  intros x g, cases d x with p n,
  { exact ⟨i,p⟩ },
  { cases h x i g n with j q, exact ⟨j,q.2⟩ }
end

-- 反向推断表达没有重叠。由两项不可能不同到相等，这里明列种名相等的可判性。
theorem backwards (d : ∀ i j : I, i = j ∨ i ≠ j) :
    reverse G C ↔ alone G C :=
begin
  split,
  { intros h x i j a b c, cases d i j with yes no,
    { exact yes }, { exact false.elim (h x j a ⟨i,no,b⟩ c) } },
  { intros h x i g p a, cases p with j u, exact u.1 (h x j i g u.2 a) }
end

def partition := within G C ∧ covers G C ∧ alone G C

-- 将不越界单独加入，双向检验才完整。
theorem exact_test (i : I) (d : ∀ x, C x i ∨ ¬ C x i)
    (e : ∀ j k : I, j = k ∨ j ≠ k) :
    partition G C ↔ within G C ∧ (∀ x j, G x → (¬ C x j ↔ other C x j)) :=
begin
  split,
  { intro h, exact ⟨h.1, λ x j g,
      ⟨drop G C h.2.1 x j g, (backwards G C e).mpr h.2.2 x j g⟩⟩ },
  { intro h, exact ⟨h.1, recover G C i d (λ x j g, (h.2 x j g).mp),
      (backwards G C e).mp (λ x j g, (h.2 x j g).mpr)⟩ }
end

def domain (_ : unit) := true
def overlap (_ : unit) (_ : bool) := true
def left_only (_ : unit) (i : bool) := i = ff

-- 只从排除推断另有所属，会漏掉重叠。
theorem two_labels : forward domain overlap ∧ ¬ reverse domain overlap :=
begin
  refine ⟨drop _ _ (λ _ _, ⟨ff,trivial⟩),_⟩,
  intro h, exact h () tt trivial ⟨ff, by intro e; cases e, trivial⟩ trivial
end

-- 满足分划仍可含空项。
theorem empty_part : partition domain left_only ∧ ¬ ∃ x, left_only x tt :=
begin
  refine ⟨⟨λ _ _ _, trivial, λ _ _, ⟨ff,rfl⟩, _⟩, _⟩,
  { intros x i j g a b, exact eq.trans a (eq.symm b) },
  { intro h, cases h with x p, change tt = ff at p, cases p }
end

-- 种名一项也没有时检验式没有实例，但非空的属尚未被覆盖。
theorem no_labels (C : unit → empty → Prop) :
    within domain C ∧ forward domain C ∧ reverse domain C ∧ ¬ covers domain C :=
begin
  refine ⟨_, _, _, _⟩,
  { intros x i, cases i }, { intros x i, cases i }, { intros x i, cases i },
  { intro h, cases h () trivial with i p, cases i }
end
end LL3M50

/-
LL3-M51 | 假言判断何时真的用到了前一项
局部 -
边界 1283
对读 1273 1313 1341
复查 1383
论题 §177 说前后两端有内在联系。一个假言句当下成立，跟它在全部遵守给定规则的解释中都成立，跟后项真正依赖前项，分别需要什么？
解释 给定一批基本事实 F，每条规则 R x y 只有一个前项 x。解释可以任选断定哪些项为真，只要接纳事实并承认全部规则。追索依赖时，途径可以为零步，因而包括同一句子。
结论 在所有这些解释中成立的假言句，恰好是后项已经能从基本事实推出，或从前项循规则能走到后项。若另有一个允许解释使后项不成立，第一种情形排除，故可取得从前项出发的推导。单一解释远不够。
见证 没有规则的两个不同项，当前都不成立，条件句成立却无普遍效力。若直接把后项列为基本事实，条件句就有普遍效力，仍没有连接前后两项的推导。
译读 hypothetisches Urteil 译“假言判断”。这里对“内在联系”只作反向试验，考察比单次材料蕴涵更强的规则约束。
留白 单前项规则是刻意限制。若准许合取前提，可能需要事实和假设合力推出结论，并无这里的二分。路径也不保证本质的根据、方向不可逆或前后项不同。
-/
namespace LL3M51
variables {X : Type} (R : X → X → Prop) (F : X → Prop)

inductive path (a : X) : X → Prop
| start : path a
| next {x y} : path x → R x y → path y

def known (b : X) := ∃ x, F x ∧ path R x b
def respects (V : X → Prop) := (∀ x, F x → V x) ∧ ∀ x y, R x y → V x → V y
def allowed (a b : X) := ∀ V, respects R F V → V a → V b

-- 规则链在任何遵守规则的解释下都保真。
theorem sound (V : X → Prop) (h : respects R F V) (a b : X)
    (p : path R a b) (w : V a) : V b :=
begin
  induction p with x y u v ih,
  { exact w }, { exact h.2 x y v ih }
end

-- 从基本事实或指定前项可达的结点合在一起，正好给出不额外添加事实的一种允许解释。
theorem generated (a : X) :
    respects R F (λ x, known R F x ∨ path R a x) :=
begin
  refine ⟨λ x f, or.inl ⟨x, f, path.start⟩, _⟩,
  intros x y r p, cases p with u v,
  { cases u with z k, exact or.inl ⟨z, k.1, path.next k.2 r⟩ },
  { exact or.inr (path.next v r) }
end

-- 把这个解释代回所有解释量词，得到完全的二分。
theorem criterion (a b : X) : allowed R F a b ↔ known R F b ∨ path R a b :=
begin
  split,
  { intro h, exact h _ (generated R F a) (or.inr path.start) },
  { intros d V h v, cases d with d d,
    { cases d with x p, exact sound R F V h x b p.2 (h.1 x p.1) },
    { exact sound R F V h a b d v } }
end

-- 排除后项本已可证这一条支路，所有解释中的条件有效性才迫使有从前项出发的链。
theorem live (a b : X) (w : ∃ V, respects R F V ∧ ¬ V b) :
    allowed R F a b ↔ path R a b :=
begin
  refine (criterion R F a b).trans _, refine ⟨_, or.inr⟩,
  intro d, cases d with p q,
  { cases w with V h, cases p with x k,
    exact false.elim (h.2 (sound R F V h.1 x b k.2 (h.1.1 x k.1))) },
  { exact q }
end

def no_edge (_ _ : bool) := false
def absent (_ : bool) := false
def fact (x : bool) := x = tt

-- 单次为真、普遍有效、存在规则路径三者彼此可分。
theorem test :
    respects no_edge absent absent ∧ (absent ff → absent tt) ∧
    ¬ allowed no_edge absent ff tt ∧ allowed no_edge fact ff tt ∧ ¬ path no_edge ff tt :=
begin
  refine ⟨⟨λ _ h, h, λ _ _ z, false.elim z⟩, λ h,h, _, _, _⟩,
  { intro h, have t : tt = ff := h (λ b, b = ff)
      ⟨λ x f, false.elim f, λ x y z, false.elim z⟩ rfl, cases t },
  { exact λ V h _, h.1 tt rfl },
  { intro p, cases p with x y q r, exact r }
end
end LL3M51

/-
LL3-M52 | 换个中项，何时能替相反的结论各找一条路
局部 -
边界 -
对读 1237 1311 1313 1317 1329 1335 1347
复查 1327 1333 1337
论题 §§183–184 先抽取形式，再说换中项甚至可证明相反的东西。旧例只检验两项不同结论。若真要肯定和否定同一谓项，能否让有关的大前提在同一范围内全部成立？
解释 x 是对象。B x i 表示它有支持肯定的第 i 种中项性质，C x j 支持否定。问能否给目标谓项 P 一个共同解释，使每个 B 都推出 P，每个 C 都推出非 P。每条规则各自使用时仍按全称消去。
结论 共同解释存在，当且仅当没有对象同时具备任一肯定侧中项和任一否定侧中项。若同一对象落在两侧上，至少不能共同接受这些前提。若把核定范围分开，同一对象在各自的样本外可以同时获得两种相反报告。
见证 三个对象中，甲与丙有第一性质，乙与丙有第二性质。只看甲就能为肯定报告找到合用的大前提，只看乙能为否定报告找到。把两个大前提都用到丙即出问题。两个不同而不相反的谓项却可以同时成立。
译读 bis zum Entgegengesetzten 暂取最强的正反读法。Nichtigkeit ... für die Wahrheit 就内容上的真理要求理解。此处特意检验一种把问题直接归给推式的解释。
留白 更换核定范围是另造的可能失误，没有说作者在此使用样本推断。大前提的证成、何种性状更本质、正反是否确为矛盾否定还须另外考证。没有从这组反例断言形式推论不保真。
-/
namespace LL3M52
variables {X I J : Type} (B : X → I → Prop) (C : X → J → Prop)

def licenses (P : X → Prop) :=
  (∀ x i, B x i → P x) ∧ (∀ x j, C x j → ¬ P x)
def split_sides := ∀ x i j, B x i → C x j → false

-- 两族相反的大前提可共用同一解释的充要条件。充分方向不需要给出额外的判定程序。
theorem possible : (∃ P, licenses B C P) ↔ split_sides B C :=
begin
  split,
  { intro t, cases t with P h, exact λ x i j a b, (h.2 x j b) (h.1 x i a) },
  { intro h, refine ⟨λ x, ∃ i, B x i, ⟨λ x i p, ⟨i,p⟩, _⟩⟩,
    intros x j b t, cases t with i a, exact h x i j a b }
end

-- 若另指定 P 在某一对象上的判断，还可确切刻画哪些位置是自由的。
theorem force_true (h : split_sides B C) (x : X) :
    (∀ P, licenses B C P → P x) ↔ ∃ i, B x i :=
begin
  split,
  { intro a, refine a (λ x, ∃ i, B x i) ⟨λ x i p, ⟨i,p⟩, _⟩,
    intros y j b t, cases t with i u, exact h y i j u b },
  { intros t P a, cases t with i p, exact a.1 x i p }
end

-- 两侧中项都没有出现的对象，可以在保持全部规则的同时给出任一评价。
theorem unconstrained (h : split_sides B C) (x : X)
    (u : ∀ i, ¬ B x i) (v : ∀ j, ¬ C x j) :
    (∃ P, licenses B C P ∧ P x) ∧ (∃ P, licenses B C P ∧ ¬ P x) :=
begin
  split,
  { refine ⟨λ y, ∀ j, ¬ C y j, ⟨λ y i p j a, h y i j p a, λ y j a f, f j a⟩, v⟩ },
  { refine ⟨λ y, ∃ i, B y i, ⟨λ y i p, ⟨i,p⟩, _⟩, _⟩,
    { intros y j b t, cases t with i a, exact h y i j a b },
    { intro t, cases t with i p, exact u i p } }
end

inductive object
| a | b | c
open object

def L (x : object) (_ : unit) := x ≠ b
def R (x : object) (_ : unit) := x ≠ a
def verdict (x : object) := x = a

-- 各自检过的两个大前提在交叉项处不能同时使用。
theorem missed :
    (∀ i, L a i → verdict a) ∧ (∀ j, R b j → ¬ verdict b) ∧
    L c () ∧ R c () ∧ ¬ ∃ P, licenses L R P :=
begin
  have u : L c () := by intro e; cases e,
  have v : R c () := by intro e; cases e,
  refine ⟨λ _ _, rfl, _, u, v, λ g, (possible L R).mp g c () () u v⟩,
  intros j p e, cases e
end

-- 若两个谓项只是不同，可以共同说明同一对象，并在另一个对象上显出差别。
theorem distinct :
    ∃ P Q : object → Prop,
      (∀ x i, L x i → P x) ∧ (∀ x i, R x i → Q x) ∧ P c ∧ Q c ∧ P a ∧ ¬ Q a :=
begin
  refine ⟨λ x, x ≠ b, λ x, x ≠ a, λ _ _ p, p, λ _ _ p, p, _, _, _, λ h, h rfl⟩;
  intro e; cases e
end
end LL3M52

/-
LL3-M53 | 前提要求加倍，究竟在数什么
局部 -
边界 1341
对读 909 1347 1363
复查 1343
论题 §185 说每一直接前提再由推论证明，要求不断加倍。若每一处都继续展开，计数的对象是前提出现的位置，还是互不相同的命题？
解释 一个尚待证成的命题 x 依固定规则换成左前提 L x 和右前提 R x。用有重复的列表保存同一层所有待证位置。rounds 每次把整层一起替换，未引入可以提前停止的公理或已知项。
结论 任意选择左右前提，经过 n 轮后的总位置数等于把初始数连续加倍 n 次。由一个结论出发，第 n 个新层可以只有两个不同命题，即使每对左右前提都不同且没有任何前提返回以前的层。
见证 第 k 层的每个命题都指向第 k 加 1 层同一对新命题。它们的编号每次都增大，没有循环，但按命题去重以后每个新层恒为两项。从一个结论开始，展开四轮有十六个待证位置。
译读 sich immer verdoppelnde Forderung 取“不断加倍的要求”。按出现位置计数最贴近这个量词。unmittelbar 取在这一个推论步骤中直接使用，不排除它在别处曾获证明。
留白 这里假定所有未决位置都生出两个新位置，没有共享证明或停止条件。若允许引用既有证明，计算负担另当别论。两项例子只区分增长速度，不能排除有无限多不同命题的情形。
-/
namespace LL3M53
variables {X : Type} (L R : X → X)

def expand : list X → list X
| [] := []
| (x :: l) := L x :: R x :: expand l

def rounds : ℕ → list X → list X
| 0 l := l
| (n+1) l := expand L R (rounds n l)

def double : ℕ → ℕ → ℕ
| 0 k := k
| (n+1) k := double n k + double n k

-- 一轮中每一处都展开，计入全部出现而不去重。
theorem one (l : list X) : (expand L R l).length = l.length + l.length :=
begin
  induction l with x l ih,
  { exact rfl },
  { change (expand L R l).length + 1 + 1 = nat.succ l.length + nat.succ l.length,
    rw [ih, nat.succ_add l.length (nat.succ l.length), nat.add_succ l.length l.length] }
end

-- 同时施行 n 轮，得到把开头的数连续加倍 n 次。
theorem count (n : ℕ) (l : list X) : (rounds L R n l).length = double n l.length :=
begin
  induction n with n ih,
  { exact rfl },
  { change (expand L R (rounds L R n l)).length = double n l.length + double n l.length,
    rw [one, ih] }
end

-- 一个命题出现在新层中，恰因旧层有一处以它为左或右前提。
theorem offered (l : list X) (y : X) :
    y ∈ expand L R l ↔ ∃ x, x ∈ l ∧ (y = L x ∨ y = R x) :=
begin
  induction l with x l ih,
  { split, { intro m, cases m }, { intro h, cases h with x p, cases p.1 } },
  { split,
    { intro m, cases list.eq_or_mem_of_mem_cons m with a b,
      { exact ⟨x, list.mem_cons_self _ _, or.inl a⟩ },
      cases list.eq_or_mem_of_mem_cons b with c d,
      { exact ⟨x, list.mem_cons_self _ _, or.inr c⟩ },
      cases ih.mp d with z u, exact ⟨z, list.mem_cons_of_mem _ u.1, u.2⟩ },
    { intro h, cases h with z u, cases list.eq_or_mem_of_mem_cons u.1 with a b,
      { subst z, cases u.2 with g g,
        { subst y, exact list.mem_cons_self _ _ },
        { subst y, exact list.mem_cons_of_mem _ (list.mem_cons_self _ _) } },
      { exact list.mem_cons_of_mem _ (list.mem_cons_of_mem _ (ih.mpr ⟨z,b,u.2⟩)) } } }
end

def left (s : ℕ × bool) := (s.1 + 1, ff)
def right (s : ℕ × bool) := (s.1 + 1, tt)
def root : ℕ × bool := (0,ff)

-- 各处的两项不同，而且每走一步都进入严格较高的一层。
theorem no_return (s : ℕ × bool) :
    left s ≠ right s ∧ s.1 < (left s).1 ∧ s.1 < (right s).1 :=
begin
  refine ⟨_, nat.lt_succ_self _, nat.lt_succ_self _⟩,
  intro e, have bad : ff = tt := congr_arg prod.snd e, cases bad
end

-- 每层非空，编号等于层数。
theorem levels (n : ℕ) :
    (∃ x, x ∈ rounds left right n [root]) ∧ ∀ x : ℕ × bool, x ∈ rounds left right n [root] → x.1 = n :=
begin
  induction n with n ih,
  { refine ⟨⟨root, list.mem_cons_self _ _⟩, _⟩, intros x m,
    cases list.eq_or_mem_of_mem_cons m with e p, { rw [e], refl }, { cases p } },
  { cases ih with t u, cases t with z p,
    refine ⟨⟨left z, (offered _ _ _ _).mpr ⟨z,p,or.inl rfl⟩⟩, _⟩,
    intros x m, cases (offered _ _ _ _).mp m with y q, cases q.2 with e e;
      subst x; exact congr_arg nat.succ (u y q.1) }
end

-- 每一新层按命题去重后恰是两项，两项都确实出现。
theorem two_in_each (n : ℕ) (x : ℕ × bool) :
    x ∈ rounds left right (n+1) [root] ↔ x = (n+1,ff) ∨ x = (n+1,tt) :=
begin
  split,
  { intro m, have p := (levels (n+1)).2 x m, cases x with k b,
    change k = n+1 at p, subst k, cases b,
    { exact or.inl rfl }, { exact or.inr rfl } },
  { intro u, cases (levels n).1 with y t, have e := (levels n).2 y t,
    apply (offered left right (rounds left right n [root]) x).mpr,
    refine ⟨y,t,_⟩, unfold left right, rw [e], exact u }
end

-- 十六个前提位置和每层两个不同命题可以同时出现。
theorem fourth : (rounds left right 4 [root]).length = 16 := rfl
end LL3M53

/-
LL3-M54 | 三格的位置轮换与有方向的前提
局部 1349 1353 1355
边界 1347
对读 1317 1329 1335 1363 1365
复查 1327 1359
论题 从 E—B—A 到 A—E—B 再到 B—A—E，每个环节怎样分别作中项？若把相邻两项一律读成从左向右的从属关系，上一格所得能否直接进入下一格？
解释 E、B、A 分别标个别、特殊、普遍。每格按小项、中项、大项记录。右端移到最左，其余顺次右移。另作比较，将各端都解释为同一域上的谓词，方向固定为外延包含。两步包含是前提，首尾包含是结论。
结论 三次轮换回到开端，任一环节在三格中恰一次处于中位。若以外延包含贯穿三格，三格的前提同时成立恰要求三者逐点同值。第一格的结论方向与下一格所需的一条前提相反。改用等号才可直接反转。
见证 两对象中，一对象才是 E，两个对象都是 B 和 A。第一格前提与结论全真，第二格所需的 A 到 E 不成立。对等号的读法，任意一格两前提成立便足以使轮换后的两前提成立。
译读 Figur 译“格”。原文没有在这三条字母串上逐一写出量与质。轮换记法依照本页次序，不把它等同于传统三段论每格的全部有效式。
留白 此处反驳的是在保持外延和方向不变时自动取用逆命题。位置角色获得轮换，不等于已证明这些环节是整体、中介根据或在内容上等同。§188 的相等是另一个比较，不由轮换推出。
-/
namespace LL3M54
inductive role
| E | B | A
open role
structure figure := (left mid right : role)
def rotate (u : figure) : figure := ⟨u.right,u.left,u.mid⟩
def one : figure := ⟨E,B,A⟩
def two := rotate one
def three := rotate two

-- 两次换位所得依次为原文第二、第三格，第三次回到第一格。
theorem order :
    two = ⟨A,E,B⟩ ∧ three = ⟨B,A,E⟩ ∧ rotate three = one :=
⟨rfl,rfl,rfl⟩

def once (r a b c : role) :=
  (r = a ∧ r ≠ b ∧ r ≠ c) ∨ (r = b ∧ r ≠ a ∧ r ≠ c) ∨ (r = c ∧ r ≠ a ∧ r ≠ b)

-- 每一项都恰有一次居中，并各有一次在左端和右端。
theorem places (r : role) :
    once r one.mid two.mid three.mid ∧
    once r one.left two.left three.left ∧ once r one.right two.right three.right :=
begin
  have d : E ≠ B := by intro h; cases h,
  have e : E ≠ A := by intro h; cases h,
  have a : B ≠ A := by intro h; cases h,
  cases r,
  { exact ⟨or.inr (or.inl ⟨rfl,d,e⟩), or.inl ⟨rfl,e,d⟩, or.inr (or.inr ⟨rfl,e,d⟩)⟩ },
  { exact ⟨or.inl ⟨rfl,ne.symm d,a⟩, or.inr (or.inr ⟨rfl,ne.symm d,a⟩),
      or.inr (or.inl ⟨rfl,a,ne.symm d⟩)⟩ },
  { exact ⟨or.inr (or.inr ⟨rfl,ne.symm a,ne.symm e⟩),
      or.inr (or.inl ⟨rfl,ne.symm e,ne.symm a⟩), or.inl ⟨rfl,ne.symm a,ne.symm e⟩⟩ }
end

def inputs (R : role → role → Prop) (u : figure) :=
  R u.left u.mid ∧ R u.mid u.right
def output (R : role → role → Prop) (u : figure) := R u.left u.right

-- 对一般有方向关系，下一格要求的是上一格首尾关系的逆向，另一个前提是复用的。
theorem next_inputs (R : role → role → Prop) (u : figure) :
    inputs R (rotate u) ↔ R u.right u.left ∧ R u.left u.mid :=
iff.rfl

variables {X : Type}
def inc (P : role → X → Prop) (i j : role) := ∀ x, P i x → P j x

-- 从属读法下，单格推理保真。
theorem step (P : role → X → Prop) (u : figure) (h : inputs (inc P) u) :
    output (inc P) u :=
λ x p, h.2 x (h.1 x p)

-- 同一方向的所有前提一起成立，会迫使三个谓词逐点等价。
theorem all_inputs (P : role → X → Prop) :
    (inputs (inc P) one ∧ inputs (inc P) two ∧ inputs (inc P) three) ↔
    ∀ x, (P E x ↔ P B x) ∧ (P B x ↔ P A x) :=
begin
  split,
  { intro h, intro x, have eb := h.1.1 x, have ba := h.1.2 x, have ae := h.2.1.1 x,
    exact ⟨⟨eb, λ p, ae (ba p)⟩, ⟨ba, λ p, eb (ae p)⟩⟩ },
  { intro h, have eb : inc P E B := λ x, (h x).1.mp,
    have ba : inc P B A := λ x, (h x).2.mp,
    have ae : inc P A E := λ x p, (h x).1.mpr ((h x).2.mpr p),
    exact ⟨⟨eb,ba⟩, ⟨ae,eb⟩, ⟨ba,ae⟩⟩ }
end

def values : role → bool → Prop
| E x := x = tt
| B x := true
| A x := true

-- 见证第一格保真也不能供给下一格所需的逆向前提。
theorem not_automatic :
    inputs (inc values) one ∧ output (inc values) one ∧ ¬ inputs (inc values) two :=
begin
  refine ⟨⟨λ _ _,trivial, λ _ _,trivial⟩, λ _ _,trivial, _⟩,
  intro h, have bad : ff = tt := h.1 ff trivial, cases bad
end

-- 相等解释下反转有独立理由，此处实用了对称和传递。
theorem equality (v : role → X) (u : figure)
    (h : inputs (λ i j, v i = v j) u) :
    inputs (λ i j, v i = v j) (rotate u) :=
⟨(h.1.trans h.2).symm, h.1⟩
end LL3M54

/-
LL3-M55 | 三格互为前提，怎样才有一棵能收束的证明树
局部 1363
边界 -
对读 1313 1341 1347 1349 1353 1355 1365 1387
复查 1343
论题 §189 指出第一格 E—B 和 B—A 两条前提分别由第三格和第二格作中介。把每一对字母的联系暂按无方向处理，形式上的圆圈是否已经给出了任一条联系的独立证明？
解释 EB、BA、EA 是三种联系。一个规则用另外两项支持余下一项。S 是在这三条规则之外已有独立依据的联系。proof 是有限证成树，叶子只准用 S。另考察单凭每项在其余两项处都有支持是否足够。
结论 树再深也不会增加一步规则能证成的联系。某项在有限树中可证，恰因它本来在 S 内，或另外两项都在 S 内。空集与只给一项均不足以得到其余项，任意两项则已足够。
见证 令三条联系都得到支持，且没有一项有外部起点。每项均有另外两条作局部支持，这个集合甚至满足两向的支持等式，然而三项都没有这种有限证明树。
译读 gegenseitig voraussetzender Vermittlungen 译“互相预设的中介”。为实现原文前提对应关系，这里先忽略字母对的方向。若坚持有向从属，须先过 LL3-M54 的方向检验。
留白 作者说的完成带有在形式上及自在的限制。有限有根的证成是另加的要求。本模型不否定自反奠基的其他解释，也没有把无方向联系自动认作反思统一。
-/
namespace LL3M55
inductive link
| EB | BA | EA
open link

variables (S : link → Prop)
inductive proof : link → Prop
| direct (i) : S i → proof i
| first : proof EB → proof BA → proof EA
| second : proof EA → proof EB → proof BA
| third : proof BA → proof EA → proof EB

def rest : link → Prop
| EB := S BA ∧ S EA
| BA := S EA ∧ S EB
| EA := S EB ∧ S BA

def once (i : link) := S i ∨ rest S i

-- 若其中一个前提本身由另两项直接支持，则它的支持中已含所追问的目标。
theorem reduce (p q r : Prop) (a : p ∨ q ∧ r) (b : q ∨ r ∧ p) :
    r ∨ p ∧ q :=
begin
  cases a with u v,
  { cases b with w z, { exact or.inr ⟨u,w⟩ }, { exact or.inl z.1 } },
  { exact or.inl v.2 }
end

-- 逐步消去嵌套。一棵有限的证成树不会比一轮规则新增更多结论。
theorem flatten (i : link) (h : proof S i) : once S i :=
begin
  induction h with j a p q u v p q u v p q u v,
  { exact or.inl a },
  { exact reduce (S EB) (S BA) (S EA) u v },
  { exact reduce (S EA) (S EB) (S BA) u v },
  { exact reduce (S BA) (S EA) (S EB) u v }
end

-- 反向把一步规则逐格落实，第三格给 EB，第二格给 BA。
theorem exact_support (i : link) : proof S i ↔ once S i :=
begin
  refine ⟨flatten S i,_⟩, intro h, cases h with a b,
  { exact proof.direct i a },
  cases i,
  { exact proof.third (proof.direct BA b.1) (proof.direct EA b.2) },
  { exact proof.second (proof.direct EA b.1) (proof.direct EB b.2) },
  { exact proof.first (proof.direct EB b.1) (proof.direct BA b.2) }
end

-- 三项均有证成，当且仅当已有一对不同的外部起点。
theorem whole :
    (∀ i, proof S i) ↔ (S EB ∧ S BA) ∨ (S EA ∧ S EB) ∨ (S BA ∧ S EA) :=
begin
  split,
  { intro h, cases flatten S EA (h EA) with a b,
    { cases flatten S EB (h EB) with p q,
      { exact or.inr (or.inl ⟨a,p⟩) }, { exact or.inr (or.inr q) } },
    { exact or.inl b } },
  { intros h i, apply (exact_support S i).mpr,
    cases h with p q,
    { cases i, { exact or.inl p.1 }, { exact or.inl p.2 }, { exact or.inr p } },
    cases q with p q,
    { cases i, { exact or.inl p.2 }, { exact or.inr p }, { exact or.inl p.1 } },
    { cases i, { exact or.inr q }, { exact or.inl q.1 }, { exact or.inl q.2 } } }
end

-- 单独给一项，只能收回原来那一项。
theorem singleton (i j : link) : proof (λ x, x = i) j ↔ j = i :=
begin
  refine (exact_support _ _).trans _, refine ⟨_, or.inl⟩,
  intro h, cases h with q p, { exact q },
  cases j; have bad := eq.trans p.1 (eq.symm p.2); cases bad
end

def empty_base (_ : link) := false
def total (_ : link) := true

-- 每条联系都被另两条支持，不代表找得到一个有独立起点的证明。
theorem circular :
    (∀ i, total i ↔ empty_base i ∨ rest total i) ∧
    (∀ i, ¬ proof empty_base i) :=
begin
  split,
  { intro i, cases i; exact ⟨λ _, or.inr ⟨trivial,trivial⟩, λ _,trivial⟩ },
  { intros i p, cases flatten empty_base i p with a b,
    { exact a }, { cases i; exact b.1 } }
end
end LL3M55

/-
LL3-M56 | 枚举、归纳与类比，哪一步预用了那个个案
局部 1373
边界 -
对读 1281 1365
复查 1269 1375
论题 §190 把逐一核定的全体、归纳求完备和按属类比区分开。若所有根据只来自这些个案，任意待考性质都可推广吗？若能独立保证性质随类转移，又要查到什么程度？
解释 G 是讨论范围，S 是已核个案，k 是用于类比的分类。转移律要求同在 G 内且同类的对象能传递待考性质。问对所有满足转移律的性质，核定 S 中的范围内个案后能否推出 G 内全体。
结论 充要条件是范围内每一项都有范围内的同类已核代表。把分类换成对象自身，条件就严格退回逐项穷尽。特意删去目标个案后还能推广到它，恰要求有另一同类代表。范围不设上界时，任意有限表都可能漏项。
见证 无穷多对象分成两类，各取首例。凡有类内转移律的性质都可从这两例推广，不受该律限制的性质却可在另一个对象上失效。任何有限自然数表都不能代表所有个体自身。
译读 Allheit 译“全体性”，Vollständigkeit 译“完备性”，Analogie 译“类比”。就枚举要求经验地逐一确认的情形，重验个案是否已在取得大前提时用过。
留白 没有把存在一张分类表当作转移律的证成。原文所说本质的普遍性比按任意标签转移更强。独立的一般理论可有别的根据，代码未验证人必死或金属导电的事实。
-/
namespace LL3M56
variables {X K : Type} (G S : X → Prop) (k : X → K)
def stable (P : X → Prop) :=
  ∀ y x, G y → G x → k y = k x → P y → P x
def tested (P : X → Prop) := ∀ x, G x → S x → P x
def represented (x : X) := ∃ y, G y ∧ S y ∧ k y = k x
def infer (x : X) := ∀ P, stable G k P → tested G S P → P x

-- 若缺少同类代表，用“在受检者中有同类代表”本身就构成不能推广的性质。
theorem local_test (x : X) (g : G x) : infer G S k x ↔ represented G S k x :=
begin
  split,
  { intro h, refine h (represented G S k) _ (λ y p q, ⟨y,p,q,rfl⟩),
    intros y z gy gz e r, cases r with u w,
    exact ⟨u, w.1, w.2.1, w.2.2.trans e⟩ },
  { intro h, cases h with y w, intros P t u,
    exact t y x w.1 g w.2.2 (u y w.1 w.2.1) }
end

-- 对所有可传递性质的全体推广，恰要每一类都有受检代表。
theorem total_test :
    (∀ P, stable G k P → tested G S P → ∀ x, G x → P x) ↔
    (∀ x, G x → represented G S k x) :=
⟨λ h x g, (local_test G S k x g).mp (λ P t w, h P t w x g),
  λ r P t w x g, (local_test G S k x g).mpr (r x g) P t w⟩

-- 不限制待考性质时，推广到个体就已要求该个体在核定范围内。
theorem enumeration (x : X) (g : G x) :
    (∀ P, tested G S P → P x) ↔ S x :=
⟨λ h, h S (λ _ _ t,t), λ p P t, t x g p⟩

-- 用对象自身作分类，代表条件也退化为同一要求。
theorem identity (x : X) (g : G x) : represented G S id x ↔ S x :=
begin
  refine ⟨_, λ h, ⟨x,g,h,rfl⟩⟩, intro t, cases t with y p,
  have e : y = x := p.2.2, exact e ▸ p.2.1
end

-- 从样本里剔除目标以后，必须真有另一个同类代表。
theorem leave_out (x : X) (g : G x) :
    infer G (λ y, S y ∧ y ≠ x) k x ↔ (∃ y, G y ∧ S y ∧ y ≠ x ∧ k y = k x) :=
begin
  refine (local_test _ _ _ _ g).trans _, split,
  { intro a, cases a with y h, exact ⟨y,h.1,h.2.1.1,h.2.1.2,h.2.2⟩ },
  { intro a, cases a with y h, exact ⟨y,h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩ }
end

def all_cases (_ : bool × ℕ) := true
def first_cases (x : bool × ℕ) := x.2 = 0

-- 两个代表可覆盖两类，却不能代表任意性质。
theorem two_cases :
    (∀ P, stable all_cases prod.fst P → tested all_cases first_cases P → ∀ x, all_cases x → P x) ∧
    ¬ (∀ P, tested all_cases first_cases P → P (tt,1)) :=
begin
  refine ⟨(total_test _ _ _).mpr _,_⟩,
  { exact λ x _, ⟨(x.1,0),trivial,rfl,rfl⟩ },
  { intro h, exact nat.succ_ne_zero 0 ((enumeration all_cases first_cases (tt,1) trivial).mp h) }
end

-- 每张有限自然数表都有未查项，这个结论允许表中重复也允许空表。
theorem finite (l : list ℕ) :
    ∃ x : ℕ, ¬ (∀ P, tested (λ _,true) (λ y, y ∈ l) P → P x) :=
begin
  have b : ∃ n : ℕ, ∀ z, z ∈ l → z < n,
  { induction l with a t ih,
    { refine ⟨0,_⟩, intros z m, cases m },
    { cases ih with n w, refine ⟨(a+1)+n,_⟩, intros z m,
      cases list.eq_or_mem_of_mem_cons m with e p,
      { subst z, exact nat.le_add_right _ _ },
      { exact nat.lt_of_lt_of_le (w z p) (nat.le_add_left _ _) } } },
  cases b with n h, refine ⟨n,_⟩,
  intro p, exact nat.lt_irrefl n (h n ((enumeration (λ _,true) (λ y, y ∈ l) n trivial).mp p))
end
end LL3M56

/-
LL3-M57 | 略去中间步骤，原来的依赖还能否收回
局部 -
边界 1347 1387
对读 1317 1341 1363 1391 1397 1655
复查 -
论题 §§186、192 要求只取已经设定的内容，又讲通过扬弃中介而有中介。拿证明中的省略作对照，若把多步压成一步，怎样辨别只少写了过程还是另添了内容？压写后能直接删去原规则吗？
解释 沿用 LL3-M02 检验规则的方法，推广到任意有限前提表，并区分增添与替换。R 给出原来的推导规则。S 是容许略写的规则。proves 用给定假设和规则归纳生成证明。要求不管从什么假设出发，加了略写后得到的每一结论仍有只用原规则的证明。
结论 这项要求当且仅当每条略写规则的结论都能由它自己列出的前提按原规则推出。证明的关键是能把叶子处的假设逐一换回对应的实际证明。若完全换掉原规则，还须检查旧证明会不会丢失。在本例中，排除中项另由外部给定的情形就足以保留其余一切结论。去掉这个条件会失去普遍保证。
见证 甲乙给出中项，中项与丙给出结论。列甲乙丙就可省掉中项。若把丙也省掉，则在甲乙齐备而丙缺席时多出一个结论。只留下压写规则，又会失去中项已由外部给定时的证明。
译读 Aufheben der Vermittlung 暂取“扬弃中介”。将中间步骤改成可展开的规则是一种现代比较。原句还谈同一普遍者、自身结合和被扬弃的他者。
留白 没有把这种推导替换说成概念自己进入客观性的运动，也没有由可证明性变成直接性或对象的存在。规则只看前提能否取得，允许重复用，不适合资源消耗问题。
-/
namespace LL3M57
variables {X : Type} (R S : list X → X → Prop) (H : X → Prop)
inductive proves : X → Prop
| leaf (x) : H x → proves x
| via {l : list X} {x} : R l x → (∀ p, p ∈ l → proves p) → proves x

def plus (l : list X) (x : X) := R l x ∨ S l x
def listed (l : list X) (x : X) := x ∈ l
def admissible := ∀ l x, S l x → proves R (listed l) x

-- 把一份证明中每个叶子所依赖的假设换成已有证明。
theorem substitute (G : X → Prop) (a : ∀ x, G x → proves R H x)
    (z : X) (p : proves R G z) : proves R H z :=
begin
  induction p with x h l x rule sub ih,
  { exact a x h },
  { exact proves.via rule ih }
end

-- 若每条略写都有完整展开，则由任意假设出发，略写带不来新结论。
theorem inline_rules (a : admissible R S) (z : X) (p : proves (plus R S) H z) :
    proves R H z :=
begin
  induction p with x k l x r sub ih,
  { exact proves.leaf x k },
  { cases r with u v,
    { exact proves.via u ih },
    { exact substitute R H (listed l) ih x (a l x v) } }
end

-- 反向用每一条略写自己的前提表作测试，得到充分必要性。
theorem criterion :
    (∀ G z, proves (plus R S) G z → proves R G z) ↔ admissible R S :=
begin
  split,
  { intros h l x s, apply h (listed l) x,
    exact proves.via (show plus R S l x, from or.inr s) (λ p m, proves.leaf p m) },
  { exact λ a G z, inline_rules R S G a z }
end

-- 二前提规则的使用方式。
theorem binary {a b c : X} (r : R [a,b] c)
    (p : proves R H a) (q : proves R H b) : proves R H c :=
begin
  apply proves.via r, intros x m,
  cases list.eq_or_mem_of_mem_cons m with u v,
  { exact u.symm ▸ p },
  cases list.eq_or_mem_of_mem_cons v with s t,
  { exact s.symm ▸ q }, { cases t }
end

inductive item
| a | b | c | m | z
open item
inductive original : list item → item → Prop
| begin_rule : original [a,b] m
| end_rule : original [m,c] z

inductive shorter : list item → item → Prop
| contract : shorter [a,b,c] z
inductive missing : list item → item → Prop
| skip_c : missing [a,b] z

-- 保留三项输入，省去中间步骤的写法有原证明作据。
theorem sound_shortcut : admissible original shorter :=
begin
  intros l x h, cases h,
  have u : proves original (listed [a,b,c]) a := proves.leaf _ (list.mem_cons_self _ _),
  have v : proves original (listed [a,b,c]) b :=
    proves.leaf _ (list.mem_cons_of_mem _ (list.mem_cons_self _ _)),
  have w : proves original (listed [a,b,c]) c :=
    proves.leaf _ (list.mem_cons_of_mem _ (list.mem_cons_of_mem _ (list.mem_cons_self _ _))),
  exact binary _ _ original.end_rule (binary _ _ original.begin_rule u v) w
end

-- 丢了第三项的规则多出了一个原来不能得到的结论。
theorem omission : ¬ admissible original missing :=
begin
  have avoid : ∀ x, proves original (listed [a,b]) x → x ≠ c ∧ x ≠ z,
  { intros x h, induction h with y p l y r sub ih,
    { unfold listed at p, cases list.eq_or_mem_of_mem_cons p with e p,
      { subst y, split; intro u; cases u },
      cases list.eq_or_mem_of_mem_cons p with e p,
      { subst y, split; intro u; cases u }, { cases p } },
    { cases r,
      { split; intro u; cases u },
      { exact false.elim ((ih c (list.mem_cons_of_mem _ (list.mem_cons_self _ _))).1 rfl) } } },
  intro h, exact (avoid z (h _ _ missing.skip_c)).2 rfl
end
-- 具体两步规则下，一个有限证明的结论若非起点，就必须有那一条末步规则。
theorem analyze (H : item → Prop) (x : item) (p : proves original H x) :
    H x ∨ (x = m ∧ H a ∧ H b) ∨ (x = z ∧ (H m ∨ H a ∧ H b) ∧ H c) :=
begin
  induction p with y w l y r sub ih,
  { exact or.inl w },
  cases r,
  { have u := ih a (list.mem_cons_self _ _),
    have v := ih b (list.mem_cons_of_mem _ (list.mem_cons_self _ _)),
    refine or.inr (or.inl ⟨rfl,_,_⟩),
    { cases u with u u, { exact u }, cases u with d d; cases d.1 },
    { cases v with v v, { exact v }, cases v with d d; cases d.1 } },
  { have u := ih m (list.mem_cons_self _ _),
    have v := ih c (list.mem_cons_of_mem _ (list.mem_cons_self _ _)),
    refine or.inr (or.inr ⟨rfl,_,_⟩),
    { cases u with u u, { exact or.inl u }, cases u with d d,
      { exact or.inr d.2 }, { cases d.1 } },
    { cases v with v v, { exact v }, cases v with d d; cases d.1 } }
end

-- 彻底删除中项及两条原规则，只保留三前提的新规则，仍能保留所有其余结论，条件是中项本身不由外部给定。
theorem erase (H : item → Prop) (h : ¬ H m) (x : item) (d : x ≠ m) :
    proves original H x ↔ proves shorter H x :=
begin
  split,
  { intro t, cases analyze H x t with g r,
    { exact proves.leaf _ g },
    cases r with u v, { exact false.elim (d u.1) },
    cases v.2.1 with p q, { exact false.elim (h p) },
    rw [v.1], apply proves.via shorter.contract, intros y mem, apply proves.leaf,
    cases list.eq_or_mem_of_mem_cons mem with e f,
    { exact e.symm ▸ q.1 }, cases list.eq_or_mem_of_mem_cons f with e f,
    { exact e.symm ▸ q.2 }, cases list.eq_or_mem_of_mem_cons f with e f,
    { exact e.symm ▸ v.2.2 }, { cases f } },
  { intro t, induction t with y f l y r sub ih,
    { exact proves.leaf y f },
    { cases r, apply substitute original H (listed [a,b,c]) _ z (sound_shortcut _ _ shorter.contract),
      intros y mem, apply ih y mem, intro e, subst y,
      cases list.eq_or_mem_of_mem_cons mem with e f, { cases e },
      cases list.eq_or_mem_of_mem_cons f with e f, { cases e },
      cases list.eq_or_mem_of_mem_cons f with e f, { cases e }, { cases f } } }
end

-- 如果另有以中项为起点的证成，删除原规则会丢掉这一种证成。
theorem external :
    proves original (listed [m,c]) z ∧ ¬ proves shorter (listed [m,c]) z :=
begin
  refine ⟨binary _ _ original.end_rule (proves.leaf _ (list.mem_cons_self _ _))
    (proves.leaf _ (list.mem_cons_of_mem _ (list.mem_cons_self _ _))), _⟩,
  have avoid : ∀ x, proves shorter (listed [m,c]) x → x = m ∨ x = c,
  { intros x t, induction t with y f l y r sub ih,
    { unfold listed at f, cases list.eq_or_mem_of_mem_cons f with e f, { exact or.inl e },
      cases list.eq_or_mem_of_mem_cons f with e f, { exact or.inr e }, { cases f } },
    { cases r, cases ih a (list.mem_cons_self _ _) with e e; cases e } },
  intro t, cases avoid z t with e e; cases e
end
end LL3M57

/-
LL3-M58 | 在理解中、设想为实有、确有实例
局部 -
边界 1397
对读 63 605 1147 1151 1391 1399
复查 1401 1403
论题 §193 摘引安瑟尔谟的一段反证。即使有一个想不到更大者的内容，从只在理解中到更大者可想这一步还需什么？若把“设想为实有”直接读成了“实有”，会在哪里预用结论？
解释 X 是可谈论的内容，不预设其对象实存。T x 为 x 在理解中，R x 为 x 确有实例，U x y 为 y 是把 x 设想为实有得到的内容，G x y 为 y 较 x 大。桥梁一给出这种设想，桥梁二将得到的内容列为严格较大者。两条都限于在理解中却无实例的情形。
结论 若有一个在理解中且没有更大可想者的给定内容，两条桥梁使否认其实例导致矛盾。若要在本演算中肯定它有实例，再给该断言的双重否定消去即可。若凡设想都保持同一个内容且比较严格，两桥甚至已使每个可想者的无实例假设导致矛盾。
见证 分别保留一条桥梁和极大内容，仍可无实例。用自然数比较，每一项都可升至下一项，两个桥梁都真，却根本没有极大者。两点的正例显示两桥并不单独迫使一切内容都实有。
译读 in intellectu、cogitari esse et in re 与 in re 分别译“在理解中”“可以想为亦在实在中”“在实在中”。术语“极大”仅表示没有更大可想者，未假设全序、唯一或比其余每项大。
留白 以可谈论的内容作为比较项，是一种重构。不给任何神学对象赋值，不假定比较标准有根据，也未从文字的可理解性得到极大内容。§193 后半对统一被预设的批评仍待独立论证。
-/
namespace LL3M58
variables {X : Type} (T R : X → Prop) (U G : X → X → Prop)

def peak (x : X) := T x ∧ ¬ ∃ y, T y ∧ G x y
def imagine := ∀ x, T x → ¬ R x → ∃ y, T y ∧ U x y
def gain := ∀ x y, T x → ¬ R x → T y → U x y → G x y
def rise := ∀ x, T x → ¬ R x → ∃ y, T y ∧ G x y

-- 从可作的设想，必须再给比较理由，才有可想的较大者。
theorem bridge (a : imagine T R U) (b : gain T R U G) : rise T R G :=
begin
  intros x tx n, cases a x tx n with y h,
  exact ⟨y,h.1,b x y tx n h.1 h.2⟩
end

-- 按否定的强度刻画这一反证。一般地，反向只能恢复存在较大者的双重否定。
theorem negative_test :
    (∀ x, peak T G x → ¬ ¬ R x) ↔
    (∀ x, T x → ¬ R x → ¬ ¬ ∃ y, T y ∧ G x y) :=
⟨λ h x t n m, h x ⟨t,m⟩ n, λ h x p n, h x p.1 n p.2⟩

-- 给极大内容可推出否认实例导致矛盾。没有使用排中律。
theorem reductio (a : imagine T R U) (b : gain T R U G)
    (x : X) (h : peak T G x) : ¬ ¬ R x :=
λ n, h.2 (bridge T R U G a b x h.1 n)

-- 若这一个实例断言可去掉双重否定，可进一步肯定它。
theorem positive (a : imagine T R U) (b : gain T R U G)
    (x : X) (h : peak T G x) (stable : (¬ ¬ R x) → R x) : R x :=
stable (reductio T R U G a b x h)

-- 若把设想成功直接读成原项已有实例，第一条桥就已使一切可想者的无实例假设导致矛盾。
theorem loaded (a : imagine T R U) (realises : ∀ x y, U x y → R x)
    (x : X) (t : T x) : ¬ ¬ R x :=
begin
  intro n, cases a x t n with y p, exact n (realises x y p.2)
end

-- 如果“设想为实有”强制不改比较项，严格增益就导致任一可想项都不能无实例。
theorem same_content (a : imagine T R U) (b : gain T R U G)
    (f : ∀ x y, U x y → x = y) (irr : ∀ x, ¬ G x x) (x : X) (t : T x) :
    ¬ ¬ R x :=
begin
  intro n, cases a x t n with y h,
  have e := f x y h.2, subst y, exact irr x (b x x t n h.1 h.2)
end

def all_of (X : Type) (_ : X) := true
def none_of (X : Type) (_ : X) := false
def no_pair (X : Type) (_ _ : X) := false

-- 只有一条桥梁时均可有极大内容而没有任何实例。
theorem independent :
    peak (all_of unit) (no_pair unit) () ∧
    (¬ none_of unit ()) ∧
    (imagine (all_of unit) (none_of unit) eq ∧
      ¬ gain (all_of unit) (none_of unit) eq (no_pair unit)) ∧
    (gain (all_of unit) (none_of unit) (no_pair unit) (no_pair unit) ∧
      ¬ imagine (all_of unit) (none_of unit) (no_pair unit)) :=
begin
  refine ⟨⟨trivial, _⟩, λ h,h, ⟨λ x _ _, ⟨x,trivial,rfl⟩,_⟩,
    ⟨λ _ _ _ _ _ h,h,_⟩⟩,
  { intro t, cases t with y k, exact k.2 },
  { intro t, exact t () () trivial (λ p,p) trivial rfl },
  { intro h, cases h () trivial (λ p,p) with y k, exact k.2 }
end

-- 两桥都成立也不给出极大项，更不能由此取得任何实例。
theorem no_peak :
    imagine (all_of ℕ) (none_of ℕ) (λ x y, y = x+1) ∧
    gain (all_of ℕ) (none_of ℕ) (λ x y, y = x+1) (<) ∧
    ¬ (∃ x, peak (all_of ℕ) (<) x) ∧ ¬ ∃ x, none_of ℕ x :=
begin
  refine ⟨λ x _ _, ⟨x+1,trivial,rfl⟩, _, _, _⟩,
  { intros x y _ _ _ e, subst y, exact nat.lt_succ_self _ },
  { intro h, cases h with x p, exact p.2 ⟨x+1,trivial,nat.lt_succ_self _⟩ },
  { intro h, cases h with x p, exact p }
end

def upper (x : bool) := x = tt
def better (x y : bool) := x = ff ∧ y = tt

-- 一个两项的相容例。有极大项、有实例又有仅在理解中的项，两桥并未迫使后二者重合。
theorem compatible :
    imagine (all_of bool) upper better ∧ gain (all_of bool) upper better better ∧
    peak (all_of bool) better tt ∧ upper tt ∧ ¬ upper ff :=
begin
  refine ⟨_, λ _ _ _ _ _ h,h, ⟨trivial,_⟩, rfl, _⟩,
  { intros x t n, cases x, { exact ⟨tt,trivial,rfl,rfl⟩ }, { exact false.elim (n rfl) } },
  { intro t, cases t with y p, cases p.2.1 },
  { intro h, cases h }
end
end LL3M58

/-
LL3-M59 | 删节引语里的条件，信已稳固之后
局部 605
边界 63
对读 41 511 537 1401
复查 -
论题 §77 注所引的后半句说，信仰稳固之后若不努力理解所信，就算疏忽。第二版序略去这一时间从句。若要把短引单独用于另一批情形，须怎样保存原有条件？
解释 X 是人及其处境。F 表示已经在信仰中坚定，S 表示致力于理解所信者，N 表示这件事上被判为疏忽。按规范性条件 F 且未努力就判疏忽来读。G 是解释者拟应用短句的范围。
结论 对任意努力和疏忽情况都能把原规则转用于 G，恰须 G 包含在 F 内。若只问在 G 内未被判疏忽时能否排除不努力，精确条件减弱为 G 内不能否定 F。要得到已努力还可显式给出努力与否可判。
见证 两个处境都未努力，只有已经坚定者被判疏忽。扩大到全体会误判。即使范围不变，也允许有人已坚定、努力、无疏忽却尚未理解成功。
译读 postquam 译“在……之后”，studere 取“致力于”。第二版序里的省略是明示的短引。安瑟尔谟作品中的发言者是博索。两处页码和文字比勘见 LL3-T193。
留白 不把短引说成黑格尔故意宣布无条件规则。真实的信念、是否疏忽及是否获得理解都没由代码判定。这里只用一个时态已经完成的条件，没有演绎信与知的全部次序。
-/
namespace LL3M59
variables {X : Type}

def clause (F S N : X → Prop) := ∀ x, F x → ¬ S x → N x

-- 短引能否换到新范围而不偷换适用者，可以用一个特定的疏忽判定作必要性测试。
theorem scope (F G : X → Prop) :
    (∀ S N, clause F S N → clause G S N) ↔ (∀ x, G x → F x) :=
begin
  split,
  { intros h x g, exact h (λ _,false) F (λ _ f _, f) x g (λ p,p) },
  { exact λ d S N h x g, h x (d x g) }
end

-- 只要求无疏忽时排除未努力，构造性证明能区分较弱的范围条件。
theorem without_neglect (F G : X → Prop) :
    (∀ S N, clause F S N → ∀ x, G x → ¬ N x → ¬ ¬ S x) ↔
    (∀ x, G x → ¬ ¬ F x) :=
begin
  split,
  { intros h x g, exact h F (λ _,false) (λ _ f n, n f) x g (λ p,p) },
  { exact λ d S N h x g n a, d x g (λ f, n (h x f a)) }
end

-- 努力与否可判时，由已经坚定且没有疏忽推出确曾努力。
theorem effort (F S N : X → Prop) (h : clause F S N)
    (x : X) (d : S x ∨ ¬ S x) (f : F x) (n : ¬ N x) : S x :=
d.elim (λ p,p) (λ a,false.elim (n (h x f a)))

def firm (x : bool) := x = tt
def never (_ : bool) := false
def everywhere (_ : bool) := true

-- 限在已经坚定的范围内成立的条件，移到所有处境便可能失败。
theorem lost_condition :
    clause firm never firm ∧ ¬ clause everywhere never firm :=
begin
  refine ⟨λ x f _,f,_⟩, intro t, have bad : ff = tt := t ff trivial (λ p,p), cases bad
end

-- 给出一个确已努力而并未成功的处境，规范条件和没有疏忽都成立。
theorem not_success :
    ∃ F S N understood : bool → Prop, clause F S N ∧
      F tt ∧ ¬ N tt ∧ S tt ∧ ¬ understood tt :=
⟨firm,firm,never,never,λ _ f n, n f,rfl,λ q,q,rfl,λ q,q⟩
end LL3M59

/-
LL3-M60 | 无外部输入与前定和谐
局部 -
边界 1411
对读 1417 1423
复查 1409
论题 §194 从单子内在发展谈到和谐中的非自立。各自依内部规律发展是否排除相互符合？若又要求任取两种局部状态都合得来，会发生什么？
解释 两列状态分别只依 f、g 变化。p、q 将不同视角译到同一可比较的方面 W。相合指 p a = q b。给每侧一组代表是额外覆盖条件，每个 w 都分别有 a、b 表示它。
结论 相合能保持一步，等价于一切有限步都保持。若双方都给全代表，又等价于两方所表出的这一个方面有同一套演化律，且该律逐点唯一。若一切组合都相合，W 在有代表条件下不超过一个值。
见证 两列反向读数都自行翻转，同步后始终相合，但随意配对不行。把一边的翻转改成停驻可破坏和谐。缺一侧的覆盖时，已有相合对可全都保持，却没有共同律。
译读 Selbständigkeit 暂分内部演化不取对方作输入与任意组合均可成立。后者是为检验特设的强读。参见《单子论》§§7、11、51、56–57、78。
留白 比较方面只取一项，各侧状态不必相同。离散时间和确定变化都是现代假设。共同律是可表示的结构，未说明谁设立秩序，未重建单子的世界表象总体，也未裁断黑格尔所谓矛盾。
-/
namespace LL3M60
variables {A B W : Type}
variables (f : A → A) (g : B → B) (p : A → W) (q : B → W)

def keep := ∀ a b, p a = q b → p (f a) = q (g b)
def common (k : W → W) :=
  (∀ a, p (f a) = k (p a)) ∧ (∀ b, q (g b) = k (q b))

def after_n {X : Type} (t : X → X) : ℕ → X → X
| 0 x := x
| (n+1) x := t (after_n n x)

-- 一步保持是任意有限步保持的充要条件，包含在任意相合状态起步的要求。
theorem runs : keep f g p q ↔
    ∀ n a b, p a = q b → p (after_n f n a) = q (after_n g n b) :=
begin
  split,
  { intros h n a b e, induction n with n ih,
    { exact e },
    { exact h _ _ ih } },
  { intros h a b e, exact h 1 a b e }
end

-- 有共同律便能从相合推到相合。
theorem transfer (k : W → W) (h : common f g p q k) : keep f g p q :=
λ a b e, (h.1 a).trans ((congr_arg k e).trans (h.2 b).symm)

-- 用双方各自给定的代表构造共同律。无须从存在量词中作无穷选择。
theorem criterion (i : W → A) (j : W → B)
    (l : ∀ w, p (i w) = w) (r : ∀ w, q (j w) = w) :
    keep f g p q ↔ ∃ k, common f g p q k :=
begin
  split,
  { intro h, refine ⟨λ w, q (g (j w)), _, _⟩,
    { intro a, exact h a _ (r _).symm },
    { intro b,
      exact (h (i (q b)) b (l _)).symm.trans
        (h _ _ ((l (q b)).trans (r _).symm)) } },
  { intro h, cases h with k hk, exact transfer f g p q k hk }
end

-- 唯一性只须一方覆盖，而且只须逐项存在代表。
theorem determined (cov : ∀ w, ∃ a, p a = w)
    (k t : W → W) (h : common f g p q k) (u : common f g p q t) :
    ∀ w, k w = t w :=
begin
  intro w, cases cov w with a e, subst w,
  exact (h.1 a).symm.trans (u.1 a)
end

-- 若所有配对都相合，两侧又各能表示每个值，则可比较的方面没有差别。
theorem arbitrary (l : ∀ w, ∃ a, p a = w) (r : ∀ w, ∃ b, q b = w)
    (all_pairs : ∀ a b, p a = q b) : ∀ w v : W, w = v :=
begin
  intros w v, cases l w with a h, cases r v with b t,
  exact h.symm.trans ((all_pairs a b).trans t)
end

def flip : bool → bool
| ff := tt
| tt := ff

-- 同步的两侧用相反刻度。依自己的状态翻转与和谐可以并存，任意组合与之有别。
theorem opposite :
    keep flip flip id flip ∧ (id ff = flip tt) ∧
    (¬ ∀ a b, id a = flip b) ∧ ¬ keep flip id id flip :=
begin
  refine ⟨λ a b h, (show flip a = flip (flip b), from congr_arg flip h), rfl, _, _⟩,
  { intro h, have e : ff = tt := h ff ff, cases e },
  { intro h, have e : tt = ff := h ff tt rfl, cases e }
end

def update (ab : bool × bool) := (ab.2,ab.2)
def view (ab : bool × bool) : bool := ab.1 || ab.2
def fixed (_ : unit) := ff

-- 右方只表出假。左方表出真的两种状态下一步不同，跨侧检验碰不到该分歧。
theorem uncovered :
    view (ff,ff) = fixed () ∧ keep update id view fixed ∧
    ¬ ∃ k, common update id view fixed k :=
begin
  refine ⟨rfl, _, _⟩,
  { intros a b e, cases a with x y, cases x, all_goals {cases y},
    { exact rfl }, { cases e }, { cases e }, { cases e } },
  { intro h, cases h with k hk,
    have e : ff = tt := (hk.1 (tt,ff)).trans (hk.1 (ff,tt)).symm,
    cases e }
end
end LL3M60

/-
LL3-M61 | 相对中心能否只靠两侧关系表出
局部 -
边界 1427
对读 1349 1353 1355 1423 1433 1437
复查 1431
论题 §197 把中心性和非自立性联在同一个相对中心上。以众对象 E、相对中心 B、另一极 A 记三端。若已知哪些三项组确实成立，只抄录以 B 为中介的两个关系，重组时何时不会造出新组合？
解释 T e b a 记录同一关系中成立的三项组。eb 记 b 对 e 居中心，ba 记 b 对 a 又有所依。它们取自 T，见过任一该侧搭配便记入。ea 同理。以任意两个二元关系的合取精确表达 T 称 two，以三对共同约束称 three。
结论 两侧精确表出恰要求以同一 b 成立的两组三项能互换外端。再纳入第三对，精确表出恰要求三对各有实证的每一组三项都成立。前者足以后者，反向不成立。若每个相对中心只从属于一个上端，交换条件自动成立。
见证 两端须同号的例子可由三对表达，却不能只靠共享中项。另一个两值例子中，任给两项都能且只能补出一项，三份两两登记合在一起仍会凭空生成不成立的三项组。
译读 relatives Zentrum 译“相对中心”。把一个中项须同时承担两种有方向的关系作为局部问题。三对登记只是检验 §198 三种中介读法可能丢掉的限制，不从字母顺序推出谓词包含。
留白 T 是已给的关系，未从内在否定性导出中心结构。交换性和单一上端都是模型判据，原文未明言接受。不能据此论证国家组织、重力或真正把握整体的唯一方法。
-/
namespace LL3M61
variables {E B A : Type} (T : E → B → A → Prop)

def eb (e : E) (b : B) := ∃ a, T e b a
def ba (b : B) (a : A) := ∃ e, T e b a
def ea (e : E) (a : A) := ∃ b, T e b a

def two := ∃ (r : E → B → Prop) (s : B → A → Prop),
    ∀ e b a, T e b a ↔ r e b ∧ s b a
def three := ∃ (r : E → B → Prop) (s : B → A → Prop) (t : E → A → Prop),
    ∀ e b a, T e b a ↔ r e b ∧ s b a ∧ t e a
def exchange := ∀ e e' b a a', T e b a → T e' b a' → T e b a'

-- 同一中项两侧可以独立重组是两关系表达的充要条件，不预定必须采用哪两份表。
theorem two_test : two T ↔ exchange T :=
begin
  split,
  { intro h, cases h with r h, cases h with s h,
    intros e e' b a a' p q,
    exact (h e b a').mpr ⟨((h e b a).mp p).1,((h e' b a').mp q).2⟩ },
  { intro h, refine ⟨eb T, ba T, _⟩, intros e b a, split,
    { intro p, exact ⟨⟨a,p⟩,⟨e,p⟩⟩ },
    { intro p, cases p.1 with x hx, cases p.2 with y hy,
      exact h e y b x a hx hy } }
end

-- 三对精确表达的一切可能性已经由三份投影决定。
theorem three_test :
    three T ↔ ∀ e b a, eb T e b → ba T b a → ea T e a → T e b a :=
begin
  split,
  { intro h, cases h with r h, cases h with s h, cases h with t h,
    intros e b a x y z, cases x with u hu, cases y with v hv, cases z with w hw,
    exact (h e b a).mpr ⟨((h e b u).mp hu).1,((h v b a).mp hv).2.1,((h e w a).mp hw).2.2⟩ },
  { intro h, refine ⟨eb T, ba T, ea T, _⟩, intros e b a, split,
    { intro p, exact ⟨⟨a,p⟩, ⟨e,p⟩, ⟨b,p⟩⟩ },
    { intro p, exact h e b a p.1 p.2.1 p.2.2 } }
end

-- 若每个中项至多从属一个上端，就没有换错上端的风险。
theorem parent (one : ∀ b a a', ba T b a → ba T b a' → a = a') : two T :=
begin
  apply (two_test T).mpr, intros e e' b a a' p q,
  have h := one b a a' ⟨e,p⟩ ⟨e',q⟩, subst a', exact p
end

-- 两对已足时三对仍足。
theorem monotone (p : two T) : three T :=
begin
  apply (three_test T).mpr, intros e b a x y z,
  cases x with u hu, cases y with v hv, exact (two_test T).mp p e v b u a hu hv
end

def same (e : bool) (b : unit) (a : bool) := e = a

-- 中项只有一种，上下端各自都能入组，但须同号，所以引入第三对确有增益。
theorem strict : three same ∧ ¬ two same :=
begin
  split,
  { apply (three_test same).mpr, intros e b a _ _ t, cases t with u h, exact h },
  { intro t, have h : tt = ff := (two_test same).mp t tt ff () tt ff rfl rfl, cases h }
end

def parity (e b a : bool) := bxor e b = a

-- 每个方向都可以唯一补出缺的一项。
theorem each_pair :
    (∀ e b, ∃! a, parity e b a) ∧
    (∀ b a, ∃! e, parity e b a) ∧
    (∀ e a, ∃! b, parity e b a) :=
begin
  refine ⟨λ e b, ⟨bxor e b,rfl,λ a h,h.symm⟩, _, _⟩,
  { intros b a, refine ⟨bxor b a,_,_⟩,
    { cases b; cases a; exact rfl },
    { intros e h, cases b; cases a; cases e; cases h; exact rfl } },
  { intros e a, refine ⟨bxor e a,_,_⟩,
    { cases e; cases a; exact rfl },
    { intros b h, cases e; cases a; cases b; cases h; exact rfl } }
end

-- 每对都有见证也可能是三份不同的见证，不能据此接受给定三项组。
theorem spurious :
    eb parity ff ff ∧ ba parity ff tt ∧ ea parity ff tt ∧
    (¬ parity ff ff tt) ∧ ¬ three parity :=
begin
  have x : eb parity ff ff := ⟨ff,rfl⟩,
  have y : ba parity ff tt := ⟨tt,rfl⟩,
  have z : ea parity ff tt := ⟨tt,rfl⟩,
  have n : ¬ parity ff ff tt := by intro p; cases p,
  exact ⟨x,y,z,n,λ h,n ((three_test parity).mp h ff ff tt x y z)⟩
end
end LL3M61

/-
LL3-M62 | 可再分、能复合与能还原原两端
局部 1451
边界 -
对读 1443
复查 1447 1455
论题 §202 说中性者可分，分为有差异的两端的原则又在第一过程之外。能分出一对有差异的两端、能复合为同一产物、能找回原先的两端，在什么条件下可以连在一起说？
解释 X 上的两端组成有序对。D 表示彼此确有差别，F 是第一过程，S 是另给的分离操作。要求分出不同的两端且再次合成还得此中性物，是比较用的加强条件。复原只要求同一对，准许互换次序。
结论 在此加强条件下，固定 S 能从每个有差异输入的产物复原原两端，当且仅当任何两对有差异的输入若产物相同便只差次序或完全相同。是否允许分离还可受另给的开关控制。
见证 三种记号中任意一对都给同一产物。另给的操作总能分出红与蓝并复合，却无法也找回红与绿。若用两种记号，不同的两端已唯一到次序，固定操作就够。只保留同一个合成过程，把分离许可关掉则可分性不再成立。
译读 第 196 页 in differente Extreme 读成“分为有差异的两端”，后面的 indifferenten 修饰尚待分化的客体。见校读 LL3-T202。两端的张力在模型中仅留下彼此有别这一最低要求。
留白 复合和原样复原是另行提出的检验。F 对同端输入的取值不参与判据。模型没有描述物质或实验，不能说明有别为何就是张力，两个过程的外在性又怎样在 §203 被扬弃。
-/
namespace LL3M62
variables {X N : Type}
def D (z : X × X) := z.1 ≠ z.2
def turn (z : X × X) := (z.2,z.1)
def alike (z t : X × X) := z = t ∨ z = turn t

-- 调换次序两次恰好回到原来的两端。
theorem twice (z : X × X) : turn (turn z) = z := by cases z; exact rfl

-- 即使两次比较都允许把顺序调换，结果仍是同一对。
theorem compare {z t u : X × X} (h : alike z u) (k : alike t u) : alike z t :=
begin
  cases h with a a; cases k with b b,
  { exact or.inl (a.trans b.symm) },
  { exact or.inr (a.trans ((twice u).symm.trans (congr_arg turn b.symm))) },
  { exact or.inr (a.trans (congr_arg turn b.symm)) },
  { exact or.inl (a.trans b.symm) }
end

variables (F : X × X → N) (S : N → X × X)
def stable := ∀ n, D (S n) ∧ F (S n) = n
def recover := ∀ z, D z → alike z (S (F z))
def unambiguous := ∀ z t, D z → D t → F z = F t → alike z t
def may_split (allowed : N → Prop) (n : N) :=
  allowed n ∧ ∃ z, D z ∧ F z = n

-- 即便不预设再次合成，能复原也已经排除了不同的无序输入对合到同一产物。
theorem necessary (h : recover F S) : unambiguous F :=
begin
  intros z t u v e, have p := h z u, rw [e] at p, exact compare p (h t v)
end

-- 假设分开后能复合且两端有别，无歧义就是复原的充要条件。
theorem test (s : stable F S) : recover F S ↔ unambiguous F :=
⟨necessary F S, λ h z d,h z (S (F z)) d (s _).1 (s _).2.symm⟩

-- 即使给出分离和复合的操作，是否有许可仍可独立变化。
theorem gate (s : stable F S) (g : N → Prop) (n : N) :
    may_split F g n ↔ g n :=
⟨λ x,x.1, λ p,⟨p,S n,s n⟩⟩

inductive hue
| red | blue | green
open hue
def erase {Y : Type} (_ : Y × Y) := ()
def pick (_ : unit) := (red,blue)

-- 手中这道操作能给出一对有差异的项，许可开启时可分，关闭时不可分。
theorem separate :
    stable erase pick ∧ may_split (@erase hue) (λ _, true) () ∧
    ¬ may_split (@erase hue) (λ _, false) () :=
begin
  have s : stable erase pick := λ n, ⟨by intro h; cases h,by cases n; exact rfl⟩,
  exact ⟨s, (gate erase pick s _ ()).mpr trivial, λ x,x.1⟩
end

-- 这里无论另选哪道操作都不可能从产物复原原来的两端，调换顺序也无济于事。
theorem cannot_recover : ¬ ∃ S : unit → hue × hue, recover erase S :=
begin
  intro h, cases h with S p,
  have bad := necessary erase S p (red,blue) (red,green)
    (by intro t; cases t) (by intro t; cases t) rfl,
  cases bad with k k; cases k
end

-- 只有两种记号且要求两端有别时，就算产物没有记录次序也能复原。
theorem only_two :
    stable erase (λ _, (tt,ff)) ∧ recover erase (λ _, (tt,ff)) :=
begin
  split,
  { intro n, exact ⟨by intro h; cases h,by cases n; exact rfl⟩ },
  { intros z d, cases z with x y, cases x; cases y,
    { exact false.elim (d rfl) }, { exact or.inr rfl },
    { exact or.inl rfl }, { exact false.elim (d rfl) } }
end
end LL3M62

/-
LL3-M63 | 目的在终点仍是原来的目的
局部 1461 1463
边界 -
对读 1467 1473 1481 1491 1503
复查 1495
论题 §204 把活动中维持自己与在末了仍是开初所是联在一起。§210 进而说内容在三个端项及其运动中保持同一。仅在开头和结尾核对内容，足以查出中途有没有改换目的吗？
解释 X 是可比较的结果，P i x 表示第 i 阶段的要求认可结果 x。在这种外延解释下，要求相同指对每个结果判断相同。另用 R x 记录活动确能产出的结果。只增加要求表示后段所认可的结果必也曾获前段认可。
结论 在每一步只增加要求的假设下，终点同原要求相合的充要条件是全程保持原要求。即使全程相合还需产出，才有达标见证。只想从末段达标推回最初达标，在实际可产出的范围上要求末段蕴涵初段即可。
见证 开始和结束只接受真，中途放宽为全接受。终点通过，途中已经改换要求。其他例子分别有全程不变而结果不达标，仅凭改口达标，以及表面上判定无误却未检验到全部可能结果。
译读 erhalten 译“保持”，Endursache 暂译“目的因”。以要求先于结果、结果受原要求检验这两个位置作最低限度的区分。外延相同不保证行动理由相同。
留白 有限步骤、同一结果域和只增加要求均属模型条件。外部证人可以检查符合，不等于目的自己赋予客观性。未证明目的因优于动力因，未消去目的与客观性的全部对立。
-/
namespace LL3M63
variables {X : Type} (P : ℕ → X → Prop)
def agree (i j : ℕ) := ∀ x, P i x ↔ P j x
def held (n : ℕ) := ∀ i, i ≤ n → agree P 0 i
def tight (n : ℕ) := ∀ i, i < n → ∀ x, P (i+1) x → P i x

-- 只增加要求时，任一后段通过的结果在此前每段都通过。
theorem backward {n : ℕ} (h : tight P n) {i j : ℕ} (a : i ≤ j) (b : j ≤ n) :
    ∀ x, P j x → P i x :=
begin
  induction j with j ih,
  { have e := nat.eq_zero_of_le_zero a, subst i, exact λ x p,p },
  { cases nat.eq_or_lt_of_le a with e t,
    { subst i, exact λ x p,p },
    { intros x p, exact ih (nat.le_of_lt_succ t)
        (nat.le_of_lt b) x (h j b x p) } }
end

-- 加上单向收紧条件，端点核对才足以代替全程检查。
theorem endpoints (n : ℕ) (h : tight P n) :
    agree P 0 n ↔ held P n :=
begin
  split,
  { intros e i t x, split,
    { intro p, exact backward P h t (le_refl _) x ((e x).mp p) },
    { intro p, exact backward P h (nat.zero_le _) t x p } },
  { intro k, exact k n (le_refl _) }
end

-- 若全程保持，末段达标的实际产出恰好也是初始达标的实际产出。
theorem result (R : X → Prop) (n : ℕ) (h : held P n) :
    (∃ x, R x ∧ P n x) ↔ ∃ x, R x ∧ P 0 x :=
begin
  have a := h n (le_refl _), split,
  { intro k, cases k with x t, exact ⟨x,t.1,(a x).mpr t.2⟩ },
  { intro k, cases k with x t, exact ⟨x,t.1,(a x).mp t.2⟩ }
end

-- 固定可产出的范围，只须检验其中的所有结果。若只看某一个实际结果集是否非空，条件会更弱。
theorem subranges (n : ℕ) (U : X → Prop) :
    (∀ R : X → Prop, (∀ x,R x → U x) →
      (∃ x, R x ∧ P n x) → ∃ x, R x ∧ P 0 x) ↔
    ∀ x, U x → P n x → P 0 x :=
begin
  split,
  { intros h y u q, cases h (λ x,x=y) (λ x e,e.symm ▸ u) ⟨y,rfl,q⟩ with z p,
    exact p.1 ▸ p.2 },
  { intros h R s e, cases e with y p, exact ⟨y,p.1,h y (s y p.1) p.2⟩ }
end

-- 如果可产出范围本身可以任取，推回原要求的保证等价于在所有结果上都能推回。
theorem all_ranges (n : ℕ) :
    (∀ R : X → Prop, (∃ x, R x ∧ P n x) → ∃ x, R x ∧ P 0 x) ↔
    ∀ x, P n x → P 0 x :=
begin
  split,
  { intros h y q, cases h (λ x,x=y) ⟨y,rfl,q⟩ with z p,
    exact p.1 ▸ p.2 },
  { intros h R e, cases e with y p, exact ⟨y,p.1,h y p.2⟩ }
end

def drift (i : ℕ) (x : bool) := x = tt ∨ i = 1
def original (_ : ℕ) (x : bool) := x = tt

-- 先放宽又恢复的记录，端点一样却漏掉了中途放宽，且确能交付合格项。
theorem interruption :
    agree drift 0 2 ∧ drift 2 tt ∧ ¬ held drift 2 ∧ ¬ tight drift 2 :=
begin
  have n : ¬ drift 0 ff := by intro t; cases t with e e; cases e,
  have v : drift 1 ff := or.inr rfl,
  refine ⟨_,or.inl rfl,λ h,n ((h 1 (nat.le_succ _) ff).mpr v),
    λ h,n (h 0 (nat.succ_pos _) ff v)⟩,
  intro x, split; intro p; cases p with e e,
  { exact or.inl e }, { cases e }, { exact or.inl e }, { cases e }
end

-- 目标自始至终未改，且确有产出，仍可没有一次合格的产出。
theorem no_delivery :
    held original 2 ∧ (∃ x : bool, x = ff) ∧ ¬ ∃ x, x = ff ∧ original 2 x :=
begin
  refine ⟨λ i _ x,iff.rfl,⟨ff,rfl⟩,_⟩, intro h, cases h with x u,
  have e : ff = tt := u.1.symm.trans u.2, cases e
end

-- 改口后接受假。若只见到真，原来能观察到的结果上却仍判定一致。
theorem moved :
    (drift 1 ff ∧ ¬ drift 0 ff) ∧
    (∀ x, x = tt → (drift 1 x ↔ drift 0 x)) ∧ ¬ agree drift 0 1 :=
begin
  have n : ¬ drift 0 ff := by intro t; cases t with e e; cases e,
  exact ⟨⟨or.inr rfl,n⟩,λ x e,⟨λ _,or.inl e,λ _,or.inl e⟩,
    λ h,n ((h ff).mpr (or.inr rfl))⟩
end
end LL3M63

/-
LL3-M64 | 取得工具的前提怎样进入下一步
局部 1477 1485 1487
边界 -
对读 1461 1473 1481 1495
复查 1491
论题 §206 说中项既是合目的的活动又是作为手段的客观性。§208 把控制手段的第一前提本身说成中介。若把这份前提压缩成“有这个工具”，会不会多算原来做不到的事情？
解释 给定一个目的和一批待处理材料。P a m 记可实施活动 a 并取得对于它的手段 m。U a m x 记这同一搭配作用于材料可得结果 x。两步接续要求同一个 a 和 m。k 是交给第二步的简记，可只记工具或只记活动。
结论 若任取第一步，简记都不虚增可达结果，恰要求简记相同的搭配有完全相同的后续可能。反过来，若固定第一步而任取后续，简记无损恰要求第一步不能只准许同号搭配中的一部分。
见证 两种活动和两样工具，只有同号搭配可取，只有异号搭配能奏效。每种活动和工具都确实出现，只抄工具、只抄活动，都会把无解错判为有解。若工作结果只取决于工具，则可安全地略去活动信息。
译读 Mittel 是作为手段的客体，Mitte 是含活动和受其支配的客体的中项。第一前提进入第二步在此最低限度地读作保留哪些搭配确可用。
留白 这里只问某结果可否由同一搭配达成，不保证每次都达成。任意改动前提或后续是辨别简记效力的测试。未给出概念何以有这种支配力的根据，也未证明理性的机巧。
-/
namespace LL3M64
variables {A M X K : Type} (k : A → M → K)
variables (P : A → M → Prop) (U : A → M → X → Prop)

def exact_run (x : X) := ∃ a m, P a m ∧ U a m x
def via_code (x : X) :=
  ∃ a m b n, P a m ∧ k a m = k b n ∧ U b n x

-- 合法过程仍会被简记接受，风险只在于多接了不该接的第二步。
theorem retain (x : X) (h : exact_run P U x) : via_code k P U x :=
begin
  cases h with a h, cases h with m t, exact ⟨a,m,a,m,t.1,rfl,t.2⟩
end

-- 固定后续，若简记要对任意取用条件保真，后续结果须在每个同号类内一致。
theorem outcomes :
    (∀ (Q : A → M → Prop) x, via_code k Q U x → exact_run Q U x) ↔
    (∀ a m b n, k a m = k b n → ∀ x, U a m x ↔ U b n x) :=
begin
  have one : (∀ (Q : A → M → Prop) x, via_code k Q U x → exact_run Q U x) →
    ∀ a m b n, k a m = k b n → ∀ x, U b n x → U a m x,
  { intros h a m b n e x u,
    cases h (λ c s, c=a ∧ s=m) x ⟨a,m,b,n,⟨rfl,rfl⟩,e,u⟩ with c t,
    cases t with s p, cases p with eqs q, cases eqs with r l,
    subst c, subst s, exact q },
  split,
  { intros h a m b n e x, exact ⟨one h b n a m e.symm x,one h a m b n e x⟩ },
  { intros h Q x t,
    cases t with a t, cases t with m t, cases t with b t, cases t with n p,
    exact ⟨a,m,p.1,(h a m b n p.2.1 x).mpr p.2.2⟩ }
end

-- 固定取用条件，若简记要容许后续任意检验，则同号搭配须一律同准或同禁。
theorem authority :
    (∀ V : A → M → unit → Prop, via_code k P V () → exact_run P V ()) ↔
    (∀ a m b n, k a m = k b n → P a m → P b n) :=
begin
  split,
  { intros h a m b n e p,
    cases h (λ c s _, c=b ∧ s=n) ⟨a,m,b,n,p,e,rfl,rfl⟩ with c t,
    cases t with s q, cases q with u q, cases q with r l, subst c, subst s, exact u },
  { intros h V t,
    cases t with a t, cases t with m t, cases t with b t, cases t with n p,
    exact ⟨b,n,h _ _ _ _ p.2.1 p.1,p.2.2⟩ }
end

-- 若活动对这一后续全无区别，只存工具仍可取回实际的同一搭配。
theorem tool_only (V : M → X → Prop) (x : X) :
    via_code (λ a m,m) P (λ a m,V m) x ↔ exact_run P (λ a m,V m) x :=
begin
  refine ⟨_, retain _ _ _ _⟩,
  exact (outcomes (λ (a : A) (m : M),m) (λ a m,V m)).mpr
    (λ a m b n e y, by cases e; exact iff.rfl) P x
end

def use (a m : bool) (_ : unit) := a ≠ m

-- 每种单项都能出现且两种简记都给出结果，但实无可做的组合。
theorem crossing :
    (∀ a : bool, ∃ m, a=m) ∧ (∀ m : bool, ∃ a, a=m) ∧
    via_code (λ a m,m) eq use () ∧ via_code (λ a m,a) eq use () ∧
    ¬ exact_run eq use () :=
begin
  refine ⟨λ a, ⟨a,rfl⟩, λ m, ⟨m,rfl⟩, ⟨tt,tt,ff,tt,rfl,rfl,_⟩,
    ⟨ff,ff,ff,tt,rfl,rfl,_⟩,_⟩,
  { intro e, cases e }, { intro e, cases e },
  { intro h, cases h with a t, cases t with m p, exact p.2 p.1 }
end
end LL3M64

/-
LL3-M65 | 先看材料再选与先定手段再碰材料
局部 -
边界 1477 1487 1621
对读 1463 1485 1491 1575
复查 1473
论题 有限目的面对外在材料。若对每种实际情形都能找到适合的行动和工具，在尚未分清这些情形时也能成功选取吗？增加一项观察，究竟在哪种意义上不会减少能做的事？
解释 X 是材料情形，A 是候选方案，可含活动和工具。U x a 表示在情形 x 执行 a 妥当。观察 f 把某些情形归为同一读数，菜单只能依读数而定，对每个实际读数非空，列出的每项都妥当。菜单可以多值。
结论 有妥当菜单当且仅当每个可见读数下的全部情形至少有一项共同妥当的方案。对于任意选择任务，观察 f 不比 g 少解决任务，当且仅当 f 所不能区分的情形也不能被 g 区分。此必要性只用了一项任务，即报出 g 的读数。
见证 两种材料各要一种方案。分辨材料后有解，只见一个读数时无解。另一个例子中同一选择可以产生合格和不合格结果。可能成功不推出保证成功，无结果的停摆也不算保证。
译读 vorzufindendes Objekt 读“须有现成客体可用”，Selbständigkeit des Objekts 读“客体的独立性”。能观察哪些差别、按什么顺序行动，是为研究限制所加的设定。
留白 这是一种不完全信息下的单步选择。非空菜单未构造出统一的可执行取值函数，没有宣称目的性只涉及控制，也未要求原文承诺对一切情形均保证成功。
-/
namespace LL3M65
variables {X A Y Z : Type} (f : X → Y) (g : X → Z) (U : X → A → Prop)

def works := ∃ C : Y → A → Prop,
  (∀ x, ∃ a, C (f x) a) ∧ (∀ x a, C (f x) a → U x a)
def shared := ∀ x, ∃ a, ∀ t, f x = f t → U t a
def fine := ∀ x t, f x = f t → g x = g t

-- 按读数选择的准确条件是同读数各情形所许可的方案有公共项。
theorem criterion : works f U ↔ shared f U :=
begin
  split,
  { intro h, cases h with C p, intro x, cases p.1 x with a q,
    refine ⟨a,_⟩, intros t e, apply p.2 t a, rw [← e], exact q },
  { intro h, exact ⟨λ y a, ∀ t, y = f t → U t a,h,λ x a k,k x rfl⟩ }
end

-- 读数能作更细区分时，原来所有有解的任务保持有解。
theorem refine_obs (p : fine f g) (h : works g U) : works f U :=
begin
  apply (criterion f U).mpr, intro x,
  cases (criterion g U).mp h x with a k,
  exact ⟨a,λ t e,k t (p _ _ e)⟩
end

-- 反向只需考察“报出另一种读数”这一个任务。
theorem report : works f (λ x z, g x = z) ↔ fine f g :=
begin
  refine (criterion f _).trans _, split,
  { intros h x t e, cases h x with a p, exact (p x rfl).trans (p t e).symm },
  { intros h x, exact ⟨g x,λ t e,(h x t e).symm⟩ }
end

-- “无一任务变坏”给出的观察顺序正是信息划分的细化顺序。
theorem ordering :
    (∀ (B : Type) (V : X → B → Prop), works g V → works f V) ↔ fine f g :=
begin
  split,
  { intro h, exact (report f g).mp
      (h Z (λ x z,g x = z) ((report g g).mpr (λ x t e,e))) },
  { intros h B V p, exact refine_obs f g V h p }
end

-- 每一情形分别能选不保证事先有一个统一方案。
theorem two_materials :
    (∀ x : bool, ∃ a, x = a) ∧ works (@id bool) eq ∧
    ¬ works (λ _ : bool, ()) eq :=
begin
  refine ⟨λ x, ⟨x,rfl⟩, (report id id).mpr (λ x t e,e), _⟩,
  intro t, have e : tt = ff := (report (λ _ : bool, ()) id).mp t tt ff rfl,
  cases e
end

variables {R : Type} (D : X → A → R → Prop) (G : R → Prop)
def possible (x : X) (a : A) := ∃ r, D x a r ∧ G r
def safe (x : X) (a : A) := (∃ r, D x a r) ∧ ∀ r, D x a r → G r

-- 保证成功同时要求至少有一个结果，于是也有可能成功的菜单。
theorem weaker (h : works f (safe D G)) : works f (possible D G) :=
begin
  cases h with C k, refine ⟨C,k.1,_⟩,
  intros x a p, have h := k.2 x a p, cases h.1 with r hr, exact ⟨r,hr,h.2 r hr⟩
end

def both (_ _ : unit) (_ : bool) := true
def stopped (_ _ : unit) (_ : bool) := false
def ok (r : bool) := r = tt

-- 一个选择可能有两个结果，只有一个达标。另一个选择没有结果，空真的全称句不能救它。
theorem risk :
    works id (possible both ok) ∧ ¬ works id (safe both ok) ∧
    (∀ r, stopped () () r → ok r) ∧ ¬ safe stopped ok () () :=
begin
  refine ⟨⟨λ _ _,true,λ x,⟨(),trivial⟩, λ _ _ _,⟨tt,trivial,rfl⟩⟩,
    _, λ _ h,false.elim h,_⟩,
  { intro h, cases h with C p, cases p.1 () with a t,
    have e := (p.2 () a t).2 ff trivial, cases e },
  { intro h, cases h.1 with r t, exact t }
end
end LL3M65

/-
LL3-M66 | “如此以至无穷”有几种要求
局部 -
边界 -
对读 1491 1495 1503
复查 1499
论题 §211 说有限目的的产物还可作别的目的的手段或材料。即使从眼下出发，想接多长的有限序列都能找到一条，能否续在任一已做出的结果上，或给出同一条无穷序列？
解释 R x y 记能用既有的 x 使另一个目的达成并留下 y。steps 从指定产物起只要求存在给定长度的序列。available 记任意有限段的终点。stream 额外要求给出一条同一的、每个相邻位置都能续接的序列。
结论 每个可达终点都能再用一次，等价于每个可达终点都能再接任意指定的有限步。若已给定在每个可达点怎样接的函数，便可构造一条无穷序列。只在起点有任意长的有限续接，即使强于一次可用，也不保证这两件事。
见证 初次可以任取一个自然数作剩余步数，随后每做一步须少一，到零就停。每个有限要求都有办法满足，但每个初选都限定了总步数。相反，允许一直停在真或从真转到不能继续的假，可有无穷支又有死端。
译读 und so fort ins Unendliche 暂保留“如此继续以至无穷”的开放读法。区分可再用、可任意延长、给定一条无穷支及一切前缀都能继续。
留白 本题复查旧例的量词，不裁定这里的无穷究竟要求哪一种。没有把逐项存在直接改写成一个选取函数。未触及有限目的作为外加形式的批评。
-/
namespace LL3M66
variables {X : Type} (R : X → X → Prop)
def steps : ℕ → X → Prop
| 0 x := true
| (n+1) x := ∃ y, R x y ∧ steps n y

inductive available (R : X → X → Prop) (x : X) : X → Prop
| start : available x
| more {a b} : available a → R a b → available b

def stream (x : X) := ∃ c : ℕ → X, c 0 = x ∧ ∀ n, R (c n) (c (n+1))

-- 量词必须遍历所有可达终点。一旦如此，即可从一次续接推出任意给定的有限续接。
theorem prefixes (x : X) :
    (∀ y, available R x y → ∃ z, R y z) ↔
    (∀ n y, available R x y → steps R n y) :=
begin
  split,
  { intros h n, induction n with n ih,
    { exact λ y t,trivial },
    { intros y p, cases h y p with z q, exact ⟨z,q,ih z (available.more p q)⟩ } },
  { intros h y p, cases h 1 y p with z t, exact ⟨z,t.1⟩ }
end

def iterate (f : X → X) (x : X) : ℕ → X
| 0 := x
| (n+1) := f (iterate n)

-- 指定每一步怎样接时可递归构造一条无穷支，只需保证在可达点选得正确。
theorem build (x : X) (f : X → X) (u : ∀ y, available R x y → R y (f y)) :
    stream R x :=
begin
  let c : ℕ → X := iterate f x,
  have p : ∀ n, available R x (c n),
  { intro n, induction n with n ih,
    { exact available.start },
    { exact available.more ih (u _ ih) } },
  exact ⟨c,rfl,λ n,u _ (p n)⟩
end

-- 同一条无穷支的每个位置都允许再走任意指定的有限步。
theorem tails (c : ℕ → X) (h : ∀ n, R (c n) (c (n+1))) :
    ∀ k n, steps R k (c n) :=
begin
  intro k, induction k with k ih,
  { exact λ n,trivial },
  { intro n, exact ⟨c (n+1),h n,ih (n+1)⟩ }
end

def shorter : option ℕ → option ℕ → Prop
| none (some n) := true
| (some (n+1)) (some m) := m = n
| _ _ := false

-- 可用的剩余步数刻画了所有可能长度。
theorem countdown : ∀ k n, steps shorter k (some n) ↔ k ≤ n :=
begin
  intro k, induction k with k ih,
  { intro n, exact ⟨λ _,nat.zero_le n,λ _,trivial⟩ },
  { intro n, cases n with n,
    { split,
      { intro t, cases t with y p, cases y; exact false.elim p.1 },
      { intro t, exact false.elim (nat.not_succ_le_zero k t) } },
    { split,
      { intro t, cases t with y p, cases y with m,
        { exact false.elim p.1 },
        { have e : m = n := p.1, subst m, exact nat.succ_le_succ ((ih n).mp p.2) } },
      { intro t, exact ⟨some n,rfl,(ih n).mpr (nat.le_of_succ_le_succ t)⟩ } } }
end

-- 起点能做出任意长的有限串，第一步却可能已经进了死端。
theorem unbounded :
    (∀ k, steps shorter k none) ∧
    available shorter none (some 0) ∧ ¬ ∃ y, shorter (some 0) y :=
begin
  refine ⟨_,available.more available.start trivial,_⟩,
  { intro k, cases k with k,
    { exact trivial }, { exact ⟨some k,trivial,(countdown k k).mpr (le_refl _)⟩ } },
  { intro h, cases h with y p, cases y; exact p }
end

-- 无穷支一经选定第一步，便会违反该选择给出的步数上界。
theorem no_single : ¬ stream shorter none :=
begin
  intro h, cases h with c t, have k := t.2 0, rw [t.1] at k,
  cases e : c 1 with n,
  { rw [e] at k, exact k },
  { have q := tails shorter c t.2 (n+1) 1, rw [e] at q,
    exact nat.not_succ_le_self n ((countdown _ _).mp q) }
end

def fork (a b : bool) := a = tt

-- 有一条无穷支也允许别的有限支走入死端。
theorem a_dead_end :
    stream fork tt ∧ available fork tt ff ∧ ¬ ∃ x, fork ff x :=
begin
  refine ⟨⟨λ _,tt,rfl,λ _,rfl⟩,available.more available.start rfl,_⟩,
  intro h, cases h with x e, cases e
end
end LL3M66

/-
LL3-M67 | 只列两端现有的规定，能看见它们的改变吗
局部 -
边界 1387 1469
对读 169 427 433 543 545 1397 1461 1495 1503
复查 429
论题 §204 回指导论和 §192，认为把提升写作知性推论时遗漏了两端的否定。若把这种遗漏暂读成只登记起初或有限范围内的状态，能否有一个通用公式判定后来两种片面性都曾被克服？
解释 每个时刻记录三个命题，分别表示还仅仅主观、还仅仅客观，以及所考察内容还在。起初前两项都在场，以后同一时刻两者都退出而内容在场，称 change。试验语言允许对当下原子作否定、合取、析取以及移至下一时刻。每个表达式只有有限多个符号。
结论 每个这种公式只取决于它从起点能看到的有限步。任一给定的步数都可由一个公式检查截至该步是否已出现要求的状态。若不给统一上限，没有一个该语言的公式能准确检出所有记录中的这种转变。
见证 一个记录始终维持最初状态。另一个记录与它在给定公式的全部观测范围内相同，下一步才双双改变。对每个公式都能造出这样一对。时间化且有固定终点的公式或可直接命名全程的原子不受此限制。
译读 Negation der terminorum 限定为对两端的直接性作否定。这里取消的是两项“仅仅如此”的地位。没有把主体、客体或世界本身写成假，也没有将上升的终点写成神存在。
留白 形式化的是一种有意限制的语言。时间先后、双方地位用两个标志记录、内容留存用第三个标志记录都是类比。结论不适用于任意知性推论，更未证明双重改变出于内在理由。
-/
namespace LL3M67
inductive flag
| sub | obj | content
open flag
def trace := ℕ → flag → Prop

inductive form
| atom : flag → form
| neg : form → form
| both : form → form → form
| either : form → form → form
| next : form → form
open form

def depth : form → ℕ
| (atom a) := 0
| (neg p) := depth p
| (both p q) := max (depth p) (depth q)
| (either p q) := max (depth p) (depth q)
| (next p) := depth p + 1

def reads (v : trace) : form → ℕ → Prop
| (atom a) n := v n a
| (neg p) n := ¬ reads p n
| (both p q) n := reads p n ∧ reads q n
| (either p q) n := reads p n ∨ reads q n
| (next p) n := reads p (n+1)

def matches (v w : trace) (n d : ℕ) :=
  ∀ k a, k ≤ d → (v (n+k) a ↔ w (n+k) a)

-- 为合取和析取合并两份窗口大小。用自然数上的比较直接证明，避免引入通用格论引理的额外依赖。
theorem enough (d e : ℕ) : d ≤ max d e ∧ e ≤ max d e :=
begin
  rw [max_def],
  by_cases h : e ≤ d,
  { rw [if_pos h], exact ⟨le_refl _,h⟩ },
  { rw [if_neg h], exact ⟨le_of_not_ge h,le_refl _⟩ }
end

-- 归纳处理全部语法，改动观测范围之外的记录不会改变公式真假。
theorem window (v w : trace) (p : form) :
    ∀ n, matches v w n (depth p) → (reads v p n ↔ reads w p n) :=
begin
  induction p with a p ih p q i j p q i j p ih,
  { intros n h, exact h 0 a (le_refl _) },
  { intros n h, exact not_congr (ih n h) },
  { intros n h, exact and_congr
      (i n (λ k a e,h k a (le_trans e (enough (depth p) (depth q)).1)))
      (j n (λ k a e,h k a (le_trans e (enough (depth p) (depth q)).2))) },
  { intros n h, exact or_congr
      (i n (λ k a e,h k a (le_trans e (enough (depth p) (depth q)).1)))
      (j n (λ k a e,h k a (le_trans e (enough (depth p) (depth q)).2))) },
  { intros n h, apply ih, intros k a e,
    have s := h (k+1) a (nat.succ_le_succ e),
    rw [nat.add_assoc, nat.add_comm 1 k], exact s }
end

def done (v : trace) (n : ℕ) := ¬ v n sub ∧ ¬ v n obj ∧ v n content
def change (v : trace) := v 0 sub ∧ v 0 obj ∧ ∃ n, done v n
def lasting : trace := λ _ _, true
def late (d : ℕ) (n : ℕ) (a : flag) := n ≤ d ∨ a = content

-- 一个迹从未改变，另一个在窗口后的第一步才改变。原来的内容标志仍然在场。
theorem twins (d : ℕ) :
    matches lasting (late d) 0 d ∧ ¬ change lasting ∧ change (late d) :=
begin
  have s : ¬ late d (d+1) sub,
  { intro t, cases t with h h, { exact nat.not_succ_le_self _ h }, { cases h } },
  have o : ¬ late d (d+1) obj,
  { intro t, cases t with h h, { exact nat.not_succ_le_self _ h }, { cases h } },
  refine ⟨_,_,or.inl (nat.zero_le _),or.inl (nat.zero_le _),d+1,s,o,or.inr rfl⟩,
  { intros n a e, rw [nat.zero_add], exact ⟨λ _,or.inl e,λ _,trivial⟩ },
  { intro h, cases h.2.2 with n p, exact p.1 trivial }
end

-- 不存在对不限步数的全部记录都准确的单个公式，包括不含“下一步”的公式。
theorem invisible : ¬ ∃ p : form, ∀ v : trace, reads v p 0 ↔ change v :=
begin
  intro h, cases h with p e, have k := twins (depth p),
  exact k.2.1 ((e lasting).mp
    ((window lasting (late (depth p)) p 0 k.1).mpr ((e _).mpr k.2.2)))
end

def target := both (neg (atom sub)) (both (neg (atom obj)) (atom content))
def wait_for : ℕ → form
| 0 := target
| (d+1) := next (wait_for d)

-- 指明第几步时可在原语言中写出精确测试。
theorem dated (v : trace) (d : ℕ) :
    ∀ n, reads v (wait_for d) n ↔ done v (n+d) :=
begin
  induction d with d ih,
  { intro n, exact iff.rfl },
  { intro n, change reads v (wait_for d) (n+1) ↔ done v (n+(d+1)),
    rw [nat.add_comm d 1, ← nat.add_assoc],
    exact ih (n+1) }
end

def within : ℕ → form
| 0 := target
| (d+1) := either (within d) (wait_for (d+1))

-- 给定统一的上限，就有一个公式准确检出这个范围内的改变。
theorem bounded (v : trace) (d : ℕ) :
    reads v (within d) 0 ↔ ∃ i, i ≤ d ∧ done v i :=
begin
  induction d with d ih,
  { split,
    { intro h, exact ⟨0,le_refl _,h⟩ },
    { intro h, cases h with i p, have e := nat.eq_zero_of_le_zero p.1, subst i, exact p.2 } },
  { have q := dated v (d+1) 0, rw [nat.zero_add] at q,
    split,
    { intro h, cases h with a b,
      { cases ih.mp a with i p, exact ⟨i,nat.le_succ_of_le p.1,p.2⟩ },
      { exact ⟨d+1,le_refl _,q.mp b⟩ } },
    { intro h, cases h with i p, cases nat.eq_or_lt_of_le p.1 with e t,
      { subst i, exact or.inr (q.mpr p.2) },
      { exact or.inl (ih.mpr ⟨i,nat.le_of_lt_succ t,p.2⟩) } } }
end

def test (d : ℕ) := both (both (atom sub) (atom obj)) (within d)

-- 把起初两端各执一面的限定也编入测试，使与上面不可表达的命题只差一个上限。
theorem full_test (v : trace) (d : ℕ) :
    reads v (test d) 0 ↔ v 0 sub ∧ v 0 obj ∧ ∃ i, i ≤ d ∧ done v i :=
⟨λ h,⟨h.1.1,h.1.2,(bounded v d).mp h.2⟩,
 λ h,⟨⟨h.1,h.2.1⟩,(bounded v d).mpr h.2.2⟩⟩
end LL3M67

/-
LL3-M68 | 给出外在呈现、保持自身与余下的外形
局部 -
边界 1509 1529
对读 1511 1513 1515
复查 -
论题 §§213、215 谈概念给自己的呈现，在这种形态中维持自身，又由外在性回归。试把“给出”加强成能按任意指定内容改写现成呈现。这样一来，何时会把外形中剩下的差别变成一个可独立携带的附件？
解释 read 读出内容，put 按内容改写呈现。成功要求写完能读回所指定的内容。保持要求原内容重写不改变呈现。覆盖要求连写两次等于只写末次。先选一个参照内容，借把呈现改写为参照内容来记录余项。
结论 在成功和保持下，覆盖恰等于余项在任意改写下不变，并能从原内容和余项还原原呈现。此时每个呈现与一对内容和余项来回对应，后者中只允许读作参照内容的余项。选参照不等于选一个特权真理。
见证 内容两种，外形也有两种。写入新内容时只要换过内容就把外形清空，两个基本要求都满足，换出再换回却不能复原。相反，改写只换内容而不动外形时，覆盖成立，同一内容仍有两个不同呈现。
译读 Darstellung 在这里作呈现，和 §213 下文个别主体的 Vorstellung 区分。原文未说可以任意反复改写。操作的嵌套只表达复合，不能据此给理念安排时间先后。
留白 把外形拆成可附加的独立余项，可能正削弱了“概念自身给出”的意思。该分解是额外规则的代价。没有用一对外在给定的函数说明自我规定，没有证明概念与客观性的绝对统一。
-/
namespace LL3M68
variables {O K : Type} (read : O → K) (put : O → K → O)
def succeeds := ∀ x k, read (put x k) = k
def stays := ∀ x, put x (read x) = x
def overwrite := ∀ x k l, put (put x k) l = put x l
def stable (r : K) := ∀ x k, put (put x k) r = put x r
def recovers (r : K) := ∀ x, put (put x r) (read x) = x

-- 写入覆盖旧写入时，存下参照余项可还原，而且余项不变。
theorem ahead (s : stays read put) (r : K) (w : overwrite put) :
  stable put r ∧ recovers read put r :=
⟨λ x k, w x k r, λ x, (w x r (read x)).trans (s x)⟩

-- 任意改写不变余项且可还原时，两次改写分别还原为同一个呈现。
theorem criterion (a : succeeds read put) (s : stays read put) (r : K) :
  overwrite put ↔ stable put r ∧ recovers read put r :=
begin
  refine ⟨ahead read put s r, _⟩,
  intro h, cases h with b d, intros x k l,
  have e := d (put (put x k) l),
  have f := d (put x l),
  rw [a, b, b] at e,
  rw [a, b] at f,
  exact e.symm.trans f
end

def fiber (r : K) := {x : O // read x = r}
def split (a : succeeds read put) (r : K) (x : O) : K × fiber read r :=
  (read x, ⟨put x r, a x r⟩)
def join' {r : K} (p : K × fiber read r) : O := put p.2.val p.1

-- 先分后合还原每个呈现。
theorem whole (a : succeeds read put) (s : stays read put)
  (w : overwrite put) (r : K) (x : O) :
  join' read put (split read put a r x) = x :=
(ahead read put s r w).2 x

-- 先合后分还原每一对内容和合法余项。
theorem pair (a : succeeds read put) (s : stays read put)
  (w : overwrite put) (r : K) (p : K × fiber read r) :
  split read put a r (join' read put p) = p :=
begin
  cases p with k q, cases q with x h,
  have e : put (put x k) r = x := (w x k r).trans (h ▸ s x : put x r = x),
  unfold split join',
  dsimp, exact congr (congr_arg prod.mk (a x k)) (subtype.eq e)
end

def erase (x : bool × bool) (k : bool) : bool × bool :=
  (k, if k = x.1 then x.2 else ff)

-- 换内容会清掉外形的例子。
theorem erasing :
  succeeds prod.fst erase ∧ stays prod.fst erase ∧ ¬ overwrite erase :=
begin
  refine ⟨λ x k, rfl, _, _⟩,
  { intro x, cases x with u v, cases u; exact rfl },
  { intro w, cases w (ff,tt) tt ff }
end

-- 只改内容且完全保留外形，三个要求全成立，内容仍可相同而呈现不同。
theorem separate : ∃ f : bool × bool → bool → bool × bool,
  succeeds prod.fst f ∧ stays prod.fst f ∧ overwrite f ∧
  ∃ x y : bool × bool, x.1 = y.1 ∧ x ≠ y :=
begin
  refine ⟨λ x k, (k,x.2), λ x k, rfl, _, λ x k l, rfl,
    (tt,tt), (tt,ff), rfl, _⟩,
  { intro x, cases x, refl },
  { intro h, cases h }
end
end LL3M68

/-
LL3-M69 | 对称的统一用语能补回两端的地位吗
局部 -
边界 1519 1525
对读 617 1523 1529 1663
复查 1531
论题 §214 列举多种统一说法，§215 指出它们容易把两侧中和。若用语能辨认两端是谁，却未记录哪一端统摄另一端，再补一个有方向的问句是否足够？
解释 U 比较两组描述能否区分。先把无方向说法能做的事估到最高，假定 U 恰认得同一对项目而允许对调。R x y 是对“第一项统摄第二项吗”的回答。问原先两项的次序能否由 U 加这个答案确定。这里的次序只指语义位置。
结论 确定两项的充要条件是不同两项对调时 R 不能同答。若 R 可判，这又恰要求反对称与任意两项可比较。任何完全对称的补语都无助于区分两个相异项目。只给出无向记录时，两位置仍可能由别的语境确定。
见证 两个独立的规定，各自或者在场或者缺席。把统摄解释成包含所有在场的规定，关系是反对称的，但各有一项的两端互不包含，交换仍同答。若只准三种依次增加规定的情形，保留包含问句就够了。
译读 übergreifen 暂取“统摄”，与中和并列对照。§214 明说双重运动不具时间性，故这里不以先后来规定统摄。也不把主体性混同于最后一句所区分的片面主体性。
留白 没有断定所有“统一”的实际用法均对称，或统摄是全序。若区分只涉及指定的一对，便只须在该对检查，不能借全域要求否决个别表达。§215 对过程性的第一层异议另见旧 S215。
-/
namespace LL3M69
variables {A : Type} (R : A → A → Prop)

def U (x y a b : A) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)
def reads := ∀ x y a b, U x y a b → (R x y ↔ R a b) → x = a ∧ y = b
def distinct := ∀ x y, (R x y ↔ R y x) → x = y
def anti := ∀ x y, R x y → R y x → x = y
def comparable := ∀ x y, x = y ∨ R x y ∨ R y x

-- 原记录允许对调，因此只须查对调后的答案。
theorem criterion : reads R ↔ distinct R :=
begin
  split,
  { intros h x y e, exact (h x y y x (or.inr ⟨rfl,rfl⟩) e).1 },
  { intros h x y a b p e, cases p with u v,
    { exact u },
    { cases v with s t, subst b, subst a,
      exact ⟨h x y e, (h x y e).symm⟩ } }
end

-- 可判时，既要排除两向皆可，也要排除不同项目两向皆不可。
theorem ties (d : ∀ x y, R x y ∨ ¬ R x y) :
  reads R ↔ anti R ∧ comparable R :=
begin
  apply (criterion R).trans, split,
  { intro h, split,
    { intros x y p q, exact h x y ⟨λ _, q, λ _, p⟩ },
    { intros x y, cases d x y with u v,
      { exact or.inr (or.inl u) },
      { cases d y x with t w,
        { exact or.inr (or.inr t) },
        { exact or.inl (h x y ⟨λ p, false.elim (v p), λ p, false.elim (w p)⟩) } } } },
  { intro h, intros x y e, cases h.2 x y with same f,
    { exact same },
    { cases f with a b,
      { exact h.1 x y a (e.mp a) }, { exact h.1 x y (e.mpr b) b } } }
end

-- 完全对称的补充判断只在没有两个不同项目时才可能够用。
theorem neutral (h : ∀ x y, R x y ↔ R y x) (p : reads R) :
  ∀ x y : A, x = y :=
λ x y, (criterion R).mp p x y (h x y)

def holds (x y : bool × bool) :=
  (y.1 = tt → x.1 = tt) ∧ (y.2 = tt → x.2 = tt)

-- 两种规定可独立出现，包含关系能排除两个不同项目互相统摄。
theorem no_double : anti holds :=
begin
  intros x y h k, cases x with a b, cases y with c d,
  have z : ∀ r s : bool, (r = tt → s = tt) → (s = tt → r = tt) → r = s,
  { intros r s i j, cases r; cases s,
    { exact rfl }, { exact j rfl }, { exact (i rfl).symm }, { exact rfl } },
  exact congr (congr_arg prod.mk (z a c k.1 h.1)) (z b d k.2 h.2)
end

-- 但相左且互不能包含时，补上这个问句也不够。
theorem incomparable : ¬ reads holds :=
begin
  intro h, have m := (criterion holds).mp h (tt,ff) (ff,tt),
  have a : ¬ holds (tt,ff) (ff,tt) := λ s, bool.no_confusion (s.2 rfl),
  have b : ¬ holds (ff,tt) (tt,ff) := λ s, bool.no_confusion (s.1 rfl),
  cases m ⟨λ p, false.elim (a p), λ p, false.elim (b p)⟩
end

inductive level
| empty | one | both
open level
def at_level : level → bool × bool
| empty := (ff,ff)
| one := (tt,ff)
| both := (tt,tt)

-- 限定在零项、第一项、两项三档，现可准确辨位。
theorem chain : reads (λ x y, holds (at_level x) (at_level y)) :=
begin
  apply (criterion _).mpr,
  intros x y h,
  have l : ∀ x y, holds (at_level x) (at_level y) ∨ holds (at_level y) (at_level x),
  { have n : ff = tt → tt = tt := λ _,rfl,
    have a : tt = tt → tt = tt := λ t,t,
    have b : ff = tt → ff = tt := λ t,t,
    intros i j, cases i; cases j,
    { exact or.inl ⟨b,b⟩ }, { exact or.inr ⟨n,b⟩ }, { exact or.inr ⟨n,n⟩ },
    { exact or.inl ⟨n,b⟩ }, { exact or.inl ⟨a,b⟩ }, { exact or.inr ⟨a,n⟩ },
    { exact or.inl ⟨n,n⟩ }, { exact or.inl ⟨a,n⟩ }, { exact or.inl ⟨a,a⟩ } },
  have e : at_level x = at_level y,
  { cases l x y with a b,
    { exact no_double _ _ a (h.mp a) },
    { exact no_double _ _ (h.mpr b) b } },
  cases x; cases y; cases e; exact rfl
end

-- 还可以按自然数给出任意多档，问题不在于项目总数。
theorem ranks : reads (λ x y : ℕ, y ≤ x) :=
begin
  apply (ties (λ x y : ℕ, y ≤ x) (λ x y, decidable.em (y ≤ x))).mpr,
  exact ⟨λ x y a b, nat.le_antisymm b a, λ x y, or.inr (@nat.le_total y x)⟩
end
end LL3M69

/-
LL3-M70 | 同一过程的三种读法，能否合成且只能合成一个
局部 -
边界 1541
对读 1431 1433 1447 1481 1549
复查 1545
论题 §217 兼说一个过程与三个过程，并回指 §§198、201、207。只截取关系问题。把三者理解为同一活动的三面时，分别记录的三种活动可以由同一关系完整给出吗？若能，那一关系是否已被确定？
解释 X 是整体的可能状态。p i x 表示从第 i 面看到 x 的哪一个规定。T i 记录这一面能作的过渡。共同关系 R 每步在各面都合法，且从每个具体出发点，各面所许的每一步都由 R 的某一步兑现，才称相合。这个逐出发点条件比只要求总表相合强。
结论 可合成恰要求每一面每一步在该出发点都有同时满足其他面的延伸。满足时有最大解，即全部共同合法的步。唯一解要求不能删掉其中任一步。若整体状态可判等，每一面又能给出唯一性或替代步骤，则唯一解恰要求每一步都有这样的侧面。
见证 让三面各看一位，每位允许任意变化。自由变化和三位总取相同终值都逐面忠实，整体却不同。另让三面都读同一个符号，所要终值有真有假。每张局部表能单独实现，不能合在一起。
译读 tätige Schlüsse 译“活动着的推论”。前面的三处回指各自讨论中介，不能把它们逐一等同于 §§218–220 的三个过程。此处“只能合成一个”是可识别性的附加问题。
留白 只取一步的局部结构。各面取值域统一、投影事先给定、允许选择的所有局部动作均应兑现，都须另辩。没有说明推论何以活动、主体如何自我联结，也不提供任何经验性生命过程的机制。
-/
namespace LL3M70
inductive side
| a | b | c
open side
variables {X V : Type} (p : side → X → V) (T : side → V → V → Prop)
def all_steps (x y : X) := ∀ i, T i (p i x) (p i y)
def covers (R : X → X → Prop) :=
  ∀ i x v, T i (p i x) v → ∃ y, R x y ∧ p i y = v
def realizes (R : X → X → Prop) :=
  (∀ x y, R x y → all_steps p T x y) ∧ covers p T R
def rigid :=
  ∀ R, realizes p T R → ∀ x y, all_steps p T x y → R x y

-- 有任一解时，逐面共同合法的关系给出最大解。
theorem maximum : (∃ R, realizes p T R) ↔ covers p T (all_steps p T) :=
begin
  split,
  { intro e, cases e with R h, intros i x v t, cases h.2 i x v t with y u,
    exact ⟨y, h.1 x y u.1, u.2⟩ },
  { intro h, exact ⟨_, λ x y t, t, h⟩ }
end

def alone (x y : X) (i : side) :=
  ∀ z, all_steps p T x z → p i z = p i y → z = y
def forced := ∀ x y, all_steps p T x y → ∃ i, alone p T x y i
def spare (x y : X) (i : side) :=
  ∃ z, all_steps p T x z ∧ p i z = p i y ∧ z ≠ y

-- 一步若被某一面单独指定，任何解都不能略去它。
theorem enough (f : forced p T) : rigid p T :=
begin
  intros R h x y t, cases f x y t with i k,
  cases h.2 i x (p i y) (t i) with z u,
  exact (k z (h.1 x z u.1) u.2) ▸ u.1
end

def remove_step (x y : X) (u v : X) := all_steps p T u v ∧ (u = x → v ≠ y)

-- 若三面的读数都各自有替身，删除同一步仍给出解。替身可以随所看侧面改变。
theorem deletion [decidable_eq X] (h : covers p T (all_steps p T))
    (x y : X) (s : ∀ i, spare p T x y i) :
    realizes p T (remove_step p T x y) :=
begin
  refine ⟨λ u v t, t.1, _⟩,
  intros i u v a, cases h i u v a with w g,
  by_cases ex : u = x,
  { subst u, by_cases ey : w = y,
    { subst w, cases s i with z b,
      exact ⟨z, ⟨b.1, λ _, b.2.2⟩, b.2.1.trans g.2⟩ },
    { exact ⟨w, ⟨g.1, λ _, ey⟩, g.2⟩ } },
  { exact ⟨w, ⟨g.1, λ q, false.elim (ex q)⟩, g.2⟩ }
end

-- 有解并能逐面给出唯一性或替身时，不能删步恰等于每步至少有一面指定它。
theorem uniqueness [decidable_eq X] (h : ∃ R, realizes p T R)
    (test : ∀ x y i, alone p T x y i ∨ spare p T x y i) :
  rigid p T ↔ forced p T :=
begin
  refine ⟨_, enough p T⟩, intros r x y e,
  cases test x y a with aa sa, { exact ⟨a,aa⟩ },
  cases test x y b with ab sb, { exact ⟨b,ab⟩ },
  cases test x y c with ac sc, { exact ⟨c,ac⟩ },
  have s : ∀ i, spare p T x y i,
  { intro i, cases i, exact sa, exact sb, exact sc },
  have k := r _ (deletion p T ((maximum p T).mp h) x y s) x y e,
  exact false.elim (k.2 rfl rfl)
end

def X₀ := side → bool
def project (i : side) (x : X₀) := x i
def free' (_ : side) (_ _ : bool) := true
def tied (_ y : X₀) := ∀ i j, y i = y j

-- 同值的终点已经能逐面兑现全部自由。
theorem tied_ok : realizes project free' tied :=
⟨λ _ _ _ _, trivial, λ i x v t, ⟨λ _, v, λ _ _, rfl, rfl⟩⟩

def mixed : X₀
| a := tt
| b := ff
| c := tt

-- 全自由关系也给出解，并有一个同值关系中没有的步骤。
theorem two_answers :
  realizes project free' (all_steps project free') ∧ ¬ rigid project free' :=
begin
  refine ⟨⟨λ _ _ t,t, (maximum _ _).mp ⟨tied,tied_ok⟩⟩, _⟩,
  intro h, cases h tied tied_ok mixed mixed (λ _, trivial) a b
end

def shared (_ : side) (x : bool) := x
def goal (i : side) (_ y : bool) := y = mixed i

-- 每个要求都有单独的见证，整体约束无解。
theorem conflict :
  (∀ i x, ∃ y, goal i (shared i x) (shared i y)) ∧
  ¬ ∃ R, realizes shared goal R :=
begin
  refine ⟨λ i x, ⟨mixed i,rfl⟩, _⟩,
  intro e, cases (maximum shared goal).mp e a tt tt rfl with y u,
  have h : tt = ff := (u.1 a).symm.trans (u.1 b),
  cases h
end
end LL3M70

/-
LL3-M71 | 从外在的欠缺到自身的匮乏，能否指出所缺何物
局部 1549
边界 -
对读 1481 1575 1621
复查 -
论题 §219 在说否定者又是自身的概念环节之后才说匮乏。§207 也有相对于总体而言的不足。若以自身的要求作比较尺度，什么使一项不在场足以判为匮乏？判为不完备是否总能明确指出所缺何项？
解释 N 表示内部要求，H 表示已具备的规定。完备暂读成 N 中每一项都在 H。H 只是比较用的抽象清单，不预设要求怎样形成，也不把外在对象等同于清单的补集。
结论 一项不在场对任意清单都足以判不完备，恰要求它不能被排除在 N 外。要求可判时即属于 N。给出恰列所需的有限清单且能逐项判别，就能从不完备找出缺项。面对无界编号、逐项可判的要求，把同一步骤作普遍原则恰等于相应的马尔可夫原则。
见证 一项不在场而内部从未要求它，仍可完备。找到了缺项也可能外部无从取得。无界结论是两个推理原则的条件等价，证明中没有假定这两个原则成立。
译读 Mangel 译“匮乏”，Mangelhaftes 译“有所不足”。把缺什么与什么在外分列，是为了检查自身的规定在说明匮乏时所作的工作。
留白 把自身的尺度外列成需要项已是重构。没有把一般的否定关系还原为缺件，未推出独立总体的释放、自我维持或发展。逐项可判只要求在 Prop 内逐项给出肯定或否定的析取，存在也在 Prop 内，不交付无界搜索算法。
-/
namespace LL3M71
variables {X : Type}
def whole (N H : X → Prop) := ∀ x, N x → H x
def gap (N H : X → Prop) := ∃ x, N x ∧ ¬ H x
def enough (N : X → Prop) (x : X) := ∀ H : X → Prop, ¬ H x → ¬ whole N H

-- 用要求本身作清单即可检查，孤立的不在场是否总能说明不完备。
theorem criterion (N : X → Prop) (x : X) :
  enough N x ↔ ¬ ¬ N x :=
⟨λ e a, e N a (λ y n, n), λ b H a c, b (λ n, a (c x n))⟩

-- 若内部要求可以判别，这个条件就成为确实要求该项。
theorem membership (N : X → Prop) (x : X) (d : N x ∨ ¬ N x) :
  enough N x ↔ N x :=
begin
  apply (criterion N x).trans,
  exact ⟨λ h, d.elim id (λ k, false.elim (h k)), λ n k, k n⟩
end

-- 有限逐项审查，得到覆盖证据或某项缺失的证据。
theorem inspect (H : X → Prop) (d : ∀ x, H x ∨ ¬ H x) (l : list X) :
  (∀ x, x ∈ l → H x) ∨ ∃ x, x ∈ l ∧ ¬ H x :=
begin
  induction l with x xs ih,
  { left, intros x e, cases e },
  { cases d x with a b,
    { cases ih with h e,
      { left, intros y m, cases list.eq_or_mem_of_mem_cons m with t k,
        { exact t.symm ▸ a }, { exact h y k } },
      { cases e with y q, exact or.inr ⟨y,list.mem_cons_of_mem x q.1,q.2⟩ } },
    { exact or.inr ⟨x,list.mem_cons_self _ _,b⟩ } }
end

-- 有逐项可判且恰好列全的要求表，即可把不完备变为带名称的缺项。
theorem finite (N H : X → Prop) (d : ∀ x, H x ∨ ¬ H x)
    (l : list X) (exact' : ∀ x, x ∈ l ↔ N x) :
    ¬ whole N H ↔ gap N H :=
begin
  split,
  { intro n, cases inspect H d l with a b,
    { exact false.elim (n (λ x h, a x ((exact' x).mpr h))) },
    { cases b with y v, exact ⟨y, (exact' y).mp v.1, v.2⟩ } },
  { intros g h, cases g with y v, exact v.2 (h y v.1) }
end

def check (P : ℕ → Prop) := ∀ n, P n ∨ ¬ P n
def find_missing := ∀ N H, check N → check H → ¬ whole N H → gap N H
def markov := ∀ P, check P → ¬ ¬ (∃ n, P n) → ∃ n, P n

-- 无界逐项两分下，从不完备总能指明一项，恰等于消去这类存在命题的双重否定。
theorem infinite : find_missing ↔ markov :=
begin
  split,
  { intros f P d b,
    have e := f P (λ _, false) d (λ _, or.inr id)
      (λ h, b (λ a, exists.elim a (λ n p, h n p))),
    cases e with x h, exact ⟨x,h.1⟩ },
  { intros m N H a b h, apply m (λ n, N n ∧ ¬ H n),
    { intro n, cases a n with yes no,
      { cases b n with present absent,
        { exact or.inr (λ t, t.2 present) }, { exact or.inl ⟨yes, absent⟩ } },
      { exact or.inr (λ t, no t.1) } },
    { intro no, apply h, intros n t, cases b n with yes ne,
      { exact yes }, { exact false.elim (no ⟨n,t,ne⟩) } } }
end

-- 同一不在场，换了内部要求便不同。缺项不蕴涵外部恰有相应的东西。
theorem contrast :
  ∃ N N' H O : bool → Prop, ¬ H ff ∧ whole N H ∧ gap N' H ∧
    (∀ x, N' x → ¬ H x → ¬ O x) ∧ O tt :=
begin
  refine ⟨λ x, x = tt, λ _, true, λ x, x = tt, λ x, x = tt,
    _, λ x t, t, ⟨ff,trivial,_⟩, λ x _ h, h,rfl⟩;
  intro e; cases e
end
end LL3M71

/-
LL3-M72 | 已有对应、已知对应与确信能够对应
局部 -
边界 1567 1571
对读 1511 1575 1583
复查 -
论题 §223 把两个判断的自在同一与已设为同一分开，§224 另说确信能把确信提高为真理。若特意从证据识别的角度读，已经有一个完备的对应且知道它存在，能否认出每一项的确切对应？
解释 f 为研究者给出的两列记录间的保类双射。共同可见的类由 P、Q 记。K 中的对应已逐项得到确认，别的只知保类和双射。确定一项是指所有未被证据排除的保类双射都在该项与 f 一致。
结论 在第一列能判等且可判哪些项已确认时，一项可确定，恰好当它已确认或是同类中至多剩下的唯一未确认项。因而没有直接确认过每一项也可全确定。所有候选都完整、都保类、都同意已见证据，仍可能对某项不同意。
见证 同类的两个记号，原对应照录。未确认任何一项时，交换后的对应也合法。只确认其中一个就足以确定另一个。一般证明交换任意两个同类未确认项，对无限域也适用。
译读 an sich identisch 和 als identisch gesetzt 暂作“自在地同一”和“被设定为同一”。把后者加强为可据证据唯一识别只是一项试验。确信能做到、已有对应与实际认出之间必须保留距离。
留白 把两判断拆成可对齐的两列，预给外部真对应，又允许所有保类双射，均不是原文给出的本体论。这里的证据识别不是理念的自行设定，也没有证明其对象就是它自身。
-/
namespace LL3M72
variables {X Y C : Type} (P : X → C) (Q : Y → C)
def matches (g : X → Y) :=
  (∀ x y, g x = g y → x = y) ∧ (∀ y, ∃ x, g x = y) ∧ (∀ x, Q (g x) = P x)
variables (f : X → Y) (K : X → Prop)
def clear (x : X) :=
  ∀ g, matches P Q g → (∀ y, K y → g y = f y) → g x = f x

-- 已知一项或至多只剩此项未确认时，任意候选在此都相同。
theorem suffice (h : matches P Q f) (d : ∀ y, K y ∨ ¬ K y) (x : X)
    (k : K x ∨ ∀ y, ¬ K y → P y = P x → y = x) :
    clear P Q f K x :=
begin
  intros g m e, cases k with a b,
  { exact e x a },
  { cases h.2.1 (g x) with y t, cases d y with u v,
    { have s := m.1 y x ((e y u).trans t), subst y, exact e x u },
    { have same := (h.2.2 y).symm.trans ((congr_arg Q t).trans (m.2.2 x)),
      have s := b y v same, subst y, exact t.symm } }
end

variables [decidable_eq X]
def exch (x y z : X) := if z = x then y else if z = y then x else z

-- 两次交换复原，交换相同项也允许。
theorem twice (x y z : X) : exch x y (exch x y z) = z :=
begin
  have a : exch x y x = y := if_pos rfl,
  have b : exch x y y = x,
  { by_cases n : y = x,
    { subst y, exact a },
    { unfold exch, rw [if_neg n, if_pos rfl] } },
  by_cases i : z = x, { subst z, rw [a,b] },
  by_cases j : z = y, { subst z, rw [b,a] },
  have e : exch x y z = z, { unfold exch, rw [if_neg i, if_neg j] },
  rw [e,e]
end

-- 同类中交换得到又一保类双射。
theorem other (h : matches P Q f) (x y : X) (c : P y = P x) :
    matches P Q (λ z, f (exch x y z)) :=
begin
  refine ⟨_,_,_⟩,
  { intros a b e,
    exact (twice x y a).symm.trans
      ((congr_arg (exch x y) (h.1 _ _ e)).trans (twice x y b)) },
  { intro u, cases h.2.1 u with z t,
    refine ⟨exch x y z, _⟩, dsimp, rw [twice, t] },
  { intro z, apply (h.2.2 _).trans, unfold exch,
    by_cases a : z = x,
    { subst z, rw [if_pos rfl], exact c },
    { rw [if_neg a], by_cases b : z = y,
      { subst z, rw [if_pos rfl], exact c.symm },
      { rw [if_neg b] } } }
end

-- 所有符合证据的对应都在此相同，恰好要求此项已确认或同类中没有另一未确认项。
theorem criterion (h : matches P Q f) (d : ∀ y, K y ∨ ¬ K y) (x : X) :
    clear P Q f K x ↔ K x ∨ ∀ y, ¬ K y → P y = P x → y = x :=
begin
  refine ⟨_, suffice P Q f K h d x⟩,
  intro a, cases d x with known new,
  { exact or.inl known },
  right, intros y n c,
  have eqn : ∀ z, K z → f (exch x y z) = f z,
  { intros z k, have i : z ≠ x := λ q, new (q ▸ k),
    have j : z ≠ y := λ q, n (q ▸ k),
    unfold exch, rw [if_neg i, if_neg j] },
  have v := a _ (other P Q f h x y c) eqn,
  have w : exch x y x = y := if_pos rfl,
  exact w.symm.trans (h.1 _ _ v)
end

def one (_ : bool) := ()
def confirmed (x : bool) := x = ff

-- 对应完整而未能识别。确认一项以后，无需直接确认另一项也已能识别。
theorem last_item :
    matches one one id ∧ ¬ clear one one id (λ _, false) tt ∧
    ¬ confirmed tt ∧ clear one one id confirmed tt :=
begin
  have h : matches one one id := ⟨λ _ _ e, e, λ x, ⟨x,rfl⟩, λ _, rfl⟩,
  refine ⟨h, _, _, _⟩,
  { intro a, cases (criterion one one id (λ _, false) h (λ _,or.inr id) tt).mp a with u v,
    { exact u }, { cases v ff id rfl } },
  { intro e, cases e },
  { apply (criterion one one id confirmed h (λ y, @decidable.em (y = ff) _) tt).mpr,
    right, intros y n c, cases y, exact false.elim (n rfl), exact rfl }
end
end LL3M72

/-
LL3-M73 | 都能消除不合，先求真和先实行可以互换吗
局部 1621
边界 1575 1629
对读 1571 1583 1613 1625
复查 -
论题 §225 用 umgekehrt 转入另一方向，§233 又说同真的理念方向相反。把两者简化成承认现成世界、调整主观认识，或依目的改变世界、保留目的，若两者都成功，它们是否能以任意次序共同得出同一结果？
解释 C s w 表示当前要求或理解和世界相合。L s w t 是按 w 把 s 改为 t，A s w v 是按 s 把 w 改为 v。分开假设有可行步骤、每步使之相合、相合后只保持原样。两边各可有多种改法。
结论 在这三项假设下，从同一点按不同次序各作两步，能有一个共同结果，恰好当起点已经相合。实际上第二步只能保留第一步所得。两方向都是对同一关系的调整，不能由此推出彼此可逆或可以交换。
见证 两端各有两种记号，要求同号，各把另一端照录，就得到两个不同终点。若相合时还可以改，则从不合点出发也可能有共同终点。若要求某端保持一个外在约束，即使目标明确也可能无可行的实践步骤。
译读 Trieb des Wissens 和 Trieb des Guten 分别作求知和求善的冲动。这里只截取哪一侧充当另一侧的准则。顺次执行是检验两方向关系的附加试验。
留白 §225 起首说一个活动，继而才在有限性中分为两向。两个目标共用 C、每步绝对成功、相合便停止改变，都不能当作原文全意。§235 还说永远设定目的和以活动产生现实，故此处不能据不交换否决其统一。
-/
namespace LL3M73
variables {S W : Type} (C : S → W → Prop)
variables (L : S → W → S → Prop) (A : S → W → W → Prop)

def available (s : S) (w : W) := (∃ t, L s w t) ∧ ∃ v, A s w v
def sound :=
  (∀ s w t, L s w t → C t w) ∧ (∀ s w v, A s w v → C s v)
def idle :=
  (∀ s w t, C s w → L s w t → t = s) ∧
  (∀ s w v, C s w → A s w v → v = w)
def meet (s : S) (w : W) := ∃ t v, (L s w t ∧ A t w v) ∧ (A s w v ∧ L s v t)

-- 先求真后实行，世界已无须改变。先实行后求真，主观一侧已无须改变。
theorem second (p : sound C L A) (q : idle C L A) (s t : S) (w v : W) :
    (L s w t → A t w v → v = w) ∧ (A s w v → L s v t → t = s) :=
⟨λ h k, q.2 t w v (p.1 s w t h) k, λ h k, q.1 s v t (p.2 s w v h) k⟩

-- 有共同结果必须起点即相合。反向只需当前点可行和相合后不再改。
theorem criterion (p : sound C L A) (q : idle C L A)
    (s : S) (w : W) (a : available L A s w) :
    meet L A s w ↔ C s w :=
begin
  split,
  { intro m, cases m with t b, cases b with v u,
    have e := (second C L A p q s t w v).2 u.2.1 u.2.2,
    exact e ▸ p.1 s w t u.1.1 },
  { intro h, cases a.1 with t l, cases a.2 with v k,
    have e := q.1 s w t h l, have d := q.2 s w v h k,
    subst t, subst v, exact ⟨s,w,⟨l,k⟩,k,l⟩ }
end

def learn (_ w t : bool) := t = w
def act (s _ v : bool) := s = v

-- 简单照录给出两种次序各自可行却互不相同的结果。
theorem copying :
  (learn ff tt tt ∧ act tt tt tt) ∧ (act ff tt ff ∧ learn ff ff ff) ∧
  ¬ meet learn act ff tt :=
begin
  have p : sound eq learn act := ⟨λ _ _ _ h, h,λ _ _ _ h, h⟩,
  have q : idle eq learn act :=
    ⟨λ _ _ _ h k, k.trans h.symm, λ _ _ _ h k, k.symm.trans h⟩,
  have a : available learn act ff tt := ⟨⟨tt,rfl⟩,ff,rfl⟩,
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,λ h, bool.no_confusion ((criterion eq _ _ p q ff tt a).mp h)⟩
end

def agree (s w : bool) := s = tt ∨ w = tt
def change (_ _ x : bool) := x = tt

-- 两边相合仍可再改一侧时，起初不合的两条路也可能会合。
theorem keep_moving :
  sound agree change change ∧ ¬ agree ff ff ∧ meet change change ff ff :=
begin
  refine ⟨⟨λ _ _ _ h, or.inl h, λ _ _ _ h, or.inr h⟩, _, tt, tt, ⟨rfl,rfl⟩, rfl,rfl⟩,
  intro h, cases h with a b, cases a, cases b
end

-- 若客观一侧有不可改变而目的不承认的规定，实践一侧不能既可行又可靠。
theorem limit (p : sound C L A) (s : S) (w : W) (I : W → Prop)
  (fixed : ∀ v, A s w v → I v) (against : ∀ v, C s v → ¬ I v) :
  ¬ ∃ v, A s w v :=
begin
  intro m, cases m with v h, exact against v (p.2 s w v h) (fixed v h)
end
end LL3M73

/-
LL3-M74 | 达到是否要求活动终止
局部 1629
边界 -
对读 481 1571 1575 1621
复查 1625
论题 §235 在同一句写善已达到，又写永远设定目的和通过活动产生现实。若两方面都按强要求保留，达标能和真正的继续活动共存吗？与 §234 每次重新制造对立有何区别？
解释 G x 是同一个评价标准。R 记录一次完整的设定与实现。要求从 x 经任意有限次完整活动到达的每处都已达标，且每处都能真正变化。它比某处达标或有一条顺利的路线强。另行检查若把一次活动拆开、连半步也必须达标，会多出什么要求。
结论 上述条件恰好在某个达标、处处能动且对所有完整活动封闭的范围内成立。所有满足条件的点本身组成最大的这种范围。若相合要求两端逐一对应，且先变一端就在中间重新要求相合，则这一端不能改变。
见证 成对记号以同号为准。每次两端一同换号，任意次后仍相合且能再换。若强分为两步，每个中间点都不合。另有达标处既可留在达标范围也可离开的关系，能一直做对不保证对所有活动封闭。
译读 an und für sich erreicht 译“自在自为地达到”，并保留 zugleich 所联的活动。完整活动和半步的区分只为暴露检查点的选择，不把 ewig 固定翻译为自然数时间。
留白 这只是两种要求相容性的局部见证。已先给标准、变化和何时算完整，尚未从有限意志推出这三项，更没有证明善的达成或绝对理念的出现。若实际完整活动不断重造对立，恰不符合本模型的封闭要求。
-/
namespace LL3M74
variables {X : Type} (G : X → Prop) (R : X → X → Prop)
inductive reach (R : X → X → Prop) (x : X) : X → Prop
| now : reach x
| step {u v} : reach u → R u v → reach v

def active (x : X) := ∃ y, R x y ∧ y ≠ x
def sustained (x : X) := ∀ y, reach R x y → G y ∧ active R y
def domain (D : X → Prop) :=
  ∀ x, D x → G x ∧ active R x ∧ ∀ y, R x y → D y

-- 所有合格范围中的点都满足要求。
theorem upper {D : X → Prop} (h : domain G R D) (x : X) (d : D x) :
  sustained G R x :=
begin
  intros y p, have a : D y,
  { induction p with u v t b ih,
    { exact d }, { exact (h u ih).2.2 v b } },
  exact ⟨(h y a).1,(h y a).2.1⟩
end

-- 直接把要求本身当范围，所得仍合格，因此有一个最大范围。
theorem largest : domain G R (sustained G R) :=
begin
  intros x h,
  refine ⟨(h x reach.now).1,(h x reach.now).2,_⟩,
  intros y t z q, apply h z,
  induction q with u v m n ih,
  { exact reach.step reach.now t }, { exact reach.step ih n }
end

-- 可以用局部封闭性证明任意继续活动后的性质。
theorem criterion (x : X) :
  sustained G R x ↔ ∃ D, domain G R D ∧ D x :=
⟨λ h, ⟨_,largest G R,h⟩, λ e, exists.elim e (λ D h, upper G R h.1 x h.2)⟩

-- 若同一世界只容一个匹配项，先改变目的、仍要求立刻合格，就无从改变。
theorem half {S W : Type} (C : S → W → Prop)
    (unique : ∀ s t w, C s w → C t w → s = t)
    (s t : S) (w : W) (h : C s w) (diff : s ≠ t) :
    ¬ C t w :=
λ m, diff (unique s t w h m)

def fit (x : bool × bool) := x.1 = x.2
def turn (x : bool × bool) := (bnot x.1, bnot x.2)
def move (x y : bool × bool) := y = turn x

-- 所有同号点构成合格范围，每一步都不同于上一步。
theorem both : domain fit move fit :=
begin
  intros x h, cases x with s w,
  refine ⟨h,⟨turn (s,w),rfl,_⟩,_⟩,
  { intro e, cases s; cases e },
  { intros y e, unfold move at e, subst y, exact congr_arg bnot h }
end

-- 同时换号始终合格，先单换第一端则不合格。
theorem joined (x : bool × bool) (h : fit x) :
  sustained fit move x ∧ ¬ fit (bnot x.1,x.2) :=
begin
  refine ⟨upper fit move both x h,_⟩,
  exact half eq (λ s t w u v, u.trans v.symm) x.1 (bnot x.1) x.2 h
    (by cases x; cases x_fst; intro e; cases e)
end

def loose (x y : bool × bool) := move x y ∨ y = (tt,ff)

-- 保留全部成功路线再容许一次失配，起点仍达标且能变，持续条件却破坏。
theorem breakable :
  (∀ x y, move x y → loose x y) ∧ fit (tt,tt) ∧ active loose (tt,tt) ∧
    ¬ sustained fit loose (tt,tt) :=
begin
  refine ⟨λ _ _ p, or.inl p, rfl, ⟨(ff,ff),or.inl rfl,_⟩,_⟩,
  { intro e, cases e },
  { intro h, cases (h (tt,ff) (reach.step reach.now (or.inr rfl))).1 }
end
end LL3M74

/-
LL3-M75 | 略去貌似非本质的部分，所得标志够用吗
局部 1587 1595
边界 1583 1607
对读 1205 1591 1599
复查 1605
论题 §227 略去“貌似非本质的”特性，§229 把规定暂作识别的标志，并追溯定义的材料与根据。假定只保留这种标志，考察若干材料所得的定义何时既能通过材料又一定能在整个属中判对？
解释 G 为属，D 记实际考察者，P 是须识别的规定，f 是保留的标志。候选定义是只根据标志值作判断的任意谓词。通过要求在属内考察到的正、反两面都判对。保证要求存在通过的候选，且任意通过者在整个属内正确。
结论 若能判某标志在属内有无已考察的代表，保证恰须两个条件。其一，同属且同标志者对 P 总同判。其二，属内实际有的每种标志值至少考察过一次。第一项决定能否用标志，第二项决定所见材料能否约束全部候选。
见证 一种标志下既有正例又有反例，列全材料仍无正确定义。另一种情形，标志唯一地区分各项，却漏看一种标志，两个候选均能通过但在遗漏处相反。同一标志有多个对象时，反而无须列尽对象。
译读 Merkmal 作“识别标志”，Begründung 暂作“根据的提供”。以可识别性检验一个条件，不能把经验拟合改写为本质规定。§228 的综合不是在此代码里把 f 求逆。
留白 属、目标判定和候选语言都由模型预先给定。若限制允许提出哪些定义，覆盖条件可能减弱。这里未处理概念自身怎样引导认识，也未证明为何某种方法能或不能用于哲学。
-/
namespace LL3M75
variables {X V : Type} (G D P : X → Prop) (f : X → V)

def passes (q : V → Prop) := ∀ x, G x → D x → (q (f x) ↔ P x)
def fits (q : V → Prop) := ∀ x, G x → (q (f x) ↔ P x)
def safe :=
  (∃ q, passes G D P f q) ∧ (∀ q, passes G D P f q → fits G P f q)
def constant_on := ∀ x y, G x → G y → f x = f y → (P x ↔ P y)
def seen (v : V) := ∃ x, G x ∧ D x ∧ f x = v
def covered := ∀ x, G x → seen G D f (f x)

-- 同属且同标志的对象上，目标判定不变是精确识别的充要条件。
theorem identifies : (∃ q, fits G P f q) ↔ constant_on G P f :=
begin
  split,
  { intro e, cases e with q h, intros x y a b c, apply (h x a).symm.trans,
    rw [c], exact h y b },
  { intro h, refine ⟨λ v, ∃ y, G y ∧ f y = v ∧ P y, _⟩, intros x a, split,
    { intro t, cases t with y u, exact (h y x u.1 a u.2.1).mp u.2.2 },
    { intro r, exact ⟨x,a,rfl,r⟩ } }
end

-- 加上标志的代表以后，材料上的任何正确候选都能推广。
theorem sufficient (h : constant_on G P f) (c : covered G D f) :
  safe G D P f :=
begin
  cases (identifies G P f).mpr h with q u,
  refine ⟨⟨q, λ x a _,u x a⟩,_⟩,
  intros r b x a, cases c x a with y z,
  rw [← z.2.2],
  exact (b y z.1 z.2.1).trans (h y x z.1 a z.2.2)
end

-- 任取一个通过者，用“未见即拒绝”和“未见即承认”改造它，未见值上会给出反例。
theorem double (h : safe G D P f) (x : X) (gx : G x) :
    ¬ ¬ seen G D f (f x) :=
begin
  cases h.1 with q a,
  have l : passes G D P f (λ v, seen G D f v ∧ q v),
  { intros y g d, exact ⟨λ t,(a y g d).mp t.2, λ t,⟨⟨y,g,d,rfl⟩,(a y g d).mpr t⟩⟩ },
  have r : passes G D P f (λ v, seen G D f v → q v),
  { intros y g d, exact ⟨λ t,(a y g d).mp (t ⟨y,g,d,rfl⟩), λ t _,(a y g d).mpr t⟩ },
  intro n, have p := (h.2 _ r x gx).mp (λ t, false.elim (n t)),
  exact n ((h.2 _ l x gx).mpr p).1
end

-- 要排除没有任何候选通过造成的空真。代表可判时两个条件合起来精确刻画保证。
theorem criterion (d : ∀ v, seen G D f v ∨ ¬ seen G D f v) :
  safe G D P f ↔ constant_on G P f ∧ covered G D f :=
begin
  refine ⟨_, λ t,sufficient G D P f t.1 t.2⟩,
  intro h, cases h.1 with q a,
  refine ⟨(identifies G P f).mp ⟨q,h.2 q a⟩,_⟩,
  intros x g, cases d (f x) with yes no,
  { exact yes }, { exact false.elim (double G D P f h x g no) }
end

def all' (_ : bool) := true
def first (x : bool) := x = ff
def same (_ : bool) := ()

-- 看全了但保留的标志不够，同一标志下有一正一反。
theorem too_coarse :
  covered all' all' same ∧ ¬ ∃ q, passes all' all' first same q :=
begin
  refine ⟨λ x _,⟨x,trivial,trivial,rfl⟩,_⟩,
  intro e, cases e with q t,
  cases (t tt trivial trivial).mp ((t ff trivial trivial).mpr rfl)
end

-- 标志分得开，材料却没有列全标志。两个候选在未见处相反。
theorem too_little :
  (∃ q, fits all' first id q) ∧ passes all' first first id first ∧
  passes all' first first id all' ∧ ¬ fits all' first id all' :=
begin
  refine ⟨⟨first,λ x _,iff.rfl⟩,λ _ _ _,iff.rfl,λ x _ t,⟨λ _, t,λ _,trivial⟩,_⟩,
  intro h, cases (h tt trivial).mp trivial
end

-- 标志只有一种且目标确实一致时，只查一项便可。
theorem enough_one :
    safe all' first all' same ∧ ¬ first tt :=
begin
  refine ⟨sufficient _ _ _ _ (λ _ _ _ _ _, iff.rfl)
    (λ _ _, ⟨ff,trivial,rfl,rfl⟩),_⟩,
  intro e, cases e
end
end LL3M75

/-
LL3-M76 | 换一个划分方面，原来的类还能整类保留吗
局部 -
边界 1599 1607
对读 1281 1591 1595
复查 1285
论题 §230 说按某个外在考虑划分。§231 又批评按先定图式任意分类。如果两个考虑各自能给出穷尽而互斥的划分，可以原封不动把两份分类都安置在同一个上下隶属的层次中吗？
解释 f、g 是同一对象域的两个标号。标签相同即在同一类，未使用的标签不另算一类。层次要求有交集的两个类必有一个包含另一个。U x y 表示两种标准至少一种把 x 和 y 归在一起。
结论 逐项可给出包含或不包含的见证时，这种层次要求等价于 U 的传递性。若 U 传递，某类在一个交点严格伸出另一类，便在这个较大的类的每个成员处都只能由它包住另一方的类。不同范围可由不同标准居上。
见证 两个独立标志分别决定分类，三个对象已足以使 U 不传递，尽管两分类都没有重叠歧义。反过来，在甲区按一个标准细分，在乙区按另一标准细分，交叠者均可上下安置，却没有一种标准在全域都更细。
译读 Rücksicht 译“着眼的方面”。这里额外追问能否共同按层次陈列，和 §177 的排他与穷尽分开检查。
留白 交叉分类仍可有根据，允许将原类拆开、使用交叉表或让类有多个上位时可以容纳它们。即使能排成层次，也未说明划分出自概念自身，更不能把所有图表工作都归入 §231 所批评的滥用。
-/
namespace LL3M76
variables {X I J : Type} (f : X → I) (g : X → J)
def U (x y : X) := f x = f y ∨ g x = g y
def inside (x : X) := ∀ y, f y = f x → g y = g x
def nested := ∀ x, inside f g x ∨ inside g f x
def trans := ∀ x y z, U f g x y → U f g y z → U f g x z

-- 在交点处，较大的那个类可把两段归类衔接起来。
theorem forward (h : nested f g) : trans f g :=
begin
  intros x y z a b, cases h y with u v,
  { have m : g x = g y := a.elim (u x) id,
    have n : g z = g y := b.elim (λ p,u z p.symm) eq.symm,
    exact or.inr (m.trans n.symm) },
  { have m : f x = f y := a.elim id (v x),
    have n : f z = f y := b.elim eq.symm (λ p,v z p.symm),
    exact or.inl (m.trans n.symm) }
end

-- 一个 f 类在交点处伸到 g 类的外面，便在该类各处包住相应的 g 类。
theorem region (h : trans f g) (a x : X) (fa : f a = f x) (ga : g a ≠ g x)
    (z : X) (eqn : f z = f x) : inside g f z :=
begin
  intros y m,
  cases h y z x (or.inr m) (or.inl eqn) with uy vy,
  { exact uy.trans eqn.symm },
  { cases h y x a (or.inr vy) (or.inl fa.symm) with u v,
    { exact u.trans (fa.trans eqn.symm) },
    { exact false.elim (ga (v.symm.trans vy)) } }
end

-- 判断一侧是否包含，若否就给出类外的成员，已足够作反向。
theorem criterion (test : ∀ x, inside f g x ∨ ∃ a, f a = f x ∧ g a ≠ g x) :
    nested f g ↔ trans f g :=
begin
  refine ⟨forward f g,_⟩, intros h x, cases test x with u v,
  { exact or.inl u },
  { cases v with a b, exact or.inr (region f g h a x b.1 b.2 x rfl) }
end

-- 三个对象便能暴露交叉，两个坐标各自都给出划分。
theorem cross : ¬ nested (@prod.fst bool bool) prod.snd :=
begin
  intro n, have h := forward _ _ n (ff,tt) (ff,ff) (tt,ff) (or.inl rfl) (or.inr rfl),
  cases h with a b, cases a, cases b
end

def finer := ∀ x, inside f g x
def l (x : bool × bool) := (x.1, if x.1 = tt then x.2 else ff)
def r (x : bool × bool) := (x.1, if x.1 = ff then x.2 else ff)

-- 两个范围局部嵌套的方向相反，因此不存在统一的全局细分方向。
theorem alternating : nested l r ∧ ¬ finer l r ∧ ¬ finer r l :=
begin
  refine ⟨_,_,_⟩,
  { intro x, cases x with i j, cases i,
    { right, intros y e, cases y with a b, cases a,
      { exact rfl }, { cases e } },
    { left, intros y e, cases y with a b, cases a,
      { cases e }, { exact rfl } } },
  { intro u, cases u (ff,ff) (ff,tt) rfl },
  { intro v, cases v (tt,ff) (tt,tt) rfl }
end
end LL3M76

/-
LL3-M77 | 勾股命题改作定义后，能从中倒推出什么
局部 1603
边界 -
对读 1591 1595 1607 1609
复查 1605
论题 §231 区分作为材料的构造和作为中介的证明，继而试把勾股定理改作直角三角形的定义。以《几何原本》I.47–48 对读。正向和逆向各须哪些材料？得到等价后，能否照原路倒推出先前每一步？
解释 三角形有两邻边、对边和原有的直角判准。长度、正方形面积及合并运算均抽象给定。正向只核查将大正方形分成两块并通过等三角形的倍积转移面积的证明结构。逆向另构造同邻边的直角三角形，用正向、由正方形面积认边、三边相等保直角判定得到结论。
结论 四项假设合起来推出逆向。抽去任一项，在剩余的抽象关系上均有反例。正逆等价时的确可收回三边相同保直角判定这一限制结论。但总面积相等本身不能指定某条分割产生的两块各自等于哪一个小正方形。
见证 四个删项反例只把两种标签当长度和面积，不声称是欧氏三角形。另把 25 分为 10 与 15，合计等于 9 与 16，不能反求分块。把面积统一以半单位登记，可以保留各块由两份合成的条件。这不排斥在欧氏几何中重新作出合适的分割。
译读 Konstruktion 是取得中项材料的构造。als Definition angenommen 是改作定义的假设。电子稿 L1603 的 einfädle 依第三版读作 einfache。具体推理图见校读 LL3-T231。
留白 不从欧氏公设推出作图存在、全等、平行线和面积引理。逆向所用三边规则只保直角，弱于 I.8。反例既不证明这些引理在欧氏公理系统中独立，也未否定黑格尔关于分析次序的整体论点。
-/
namespace LL3M77
structure frame (T L A : Type) :=
(a b c : T → L) (right : T → Prop) (sq : L → A) (plus : A → A → A)
structure layout (A : Type) :=
(l r u v w z : A)

variables {T L A : Type} (F : frame T L A)
def equation (t : T) :=
  F.sq (F.c t) = F.plus (F.sq (F.a t)) (F.sq (F.b t))
def forward := ∀ t, F.right t → equation F t
def backward := ∀ t, equation F t → F.right t

def double_pair (plus : A → A → A) (l sq u v : A) :=
  l = plus u u ∧ sq = plus v v ∧ u = v

-- 等三角形的倍积相等，分别用于 BL 与 GB、CL 与 HC。
theorem doubles (add : A → A → A) (l sq u v : A) (d : double_pair add l sq u v) :
    l = sq :=
d.1.trans ((congr (congr_arg add d.2.2) d.2.2).trans d.2.1.symm)

-- I.47 的面积合并部分。另列所作图形可得、确为分割、两次倍积论证三个环节。
theorem area (D : T → layout A → Prop)
    (draw : ∀ t, F.right t → ∃ d, D t d)
    (cut : ∀ t d, F.right t → D t d → F.sq (F.c t) = F.plus d.l d.r)
    (left : ∀ t d, F.right t → D t d → double_pair F.plus d.l (F.sq (F.a t)) d.u d.v)
    (right : ∀ t d, F.right t → D t d → double_pair F.plus d.r (F.sq (F.b t)) d.w d.z) :
    forward F :=
begin
  intros t h, cases draw t h with d e, unfold equation,
  exact (cut t d h e).trans (congr (congr_arg F.plus (doubles _ _ _ _ _ (left t d h e)))
    (doubles _ _ _ _ _ (right t d h e)))
end

def construct := ∀ t, ∃ r, F.right r ∧ F.a r = F.a t ∧ F.b r = F.b t
def recognize := ∀ x y, F.sq x = F.sq y → x = y
def transport := ∀ r t, F.right r → F.a r = F.a t → F.b r = F.b t → F.c r = F.c t → F.right t

-- I.48 的中间结论。先比较两边上正方形的面积，再从面读回边。
theorem third (p : forward F) (q : recognize F)
    (t r : T) (e : equation F t) (h : F.right r)
    (a : F.a r = F.a t) (b : F.b r = F.b t) :
    F.c r = F.c t :=
q _ _ ((p r h).trans ((congr (congr_arg F.plus (congr_arg F.sq a))
  (congr_arg F.sq b)).trans e.symm))

-- 另作辅助三角形，用它的直角推出原三角形的角也直。
theorem converse (make : construct F) (p : forward F) (q : recognize F)
    (s : transport F) : backward F :=
begin
  intros t e, cases make t with r h,
  exact s r t h.1 h.2.1 h.2.2 (third F p q t r e h.1 h.2.1 h.2.2)
end

-- 反向配合正向可以恢复同三边保直角，但没有推出任意两角相等的判别法。
theorem recovered (p : forward F) (v : backward F) : transport F :=
begin
  intros r t h a b c, apply v t, unfold equation, rw [← a,← b,← c], exact p r h
end

def pos (x : bool) := x = tt
def top (_ : bool) := tt
def no_aux : frame bool bool bool := ⟨id,top,top,pos,id,bor⟩
def no_sq : frame bool bool bool := ⟨top,top,id,pos,top,bor⟩
def no_sss : frame bool bool bool := ⟨top,top,top,pos,id,bor⟩
def no_pyth : frame bool bool bool := ⟨top,top,bnot,pos,id,bor⟩

-- 没有辅助三角形的保证。正向非空，三边仍能认直角。
theorem need_construction :
    forward no_aux ∧ recognize no_aux ∧ transport no_aux ∧ ¬ backward no_aux :=
begin
  refine ⟨_,λ _ _ h,h,λ r t h a b c,(a.symm : t = r).trans h,_⟩,
  { intros t h, cases t; exact rfl },
  { intro v, cases v ff rfl }
end

-- 两种“长度”的平方同值，能作辅助图而无法由面积约回边。
theorem need_recognition :
    construct no_sq ∧ forward no_sq ∧ transport no_sq ∧ ¬ backward no_sq :=
begin
  refine ⟨λ t,⟨tt,rfl,rfl,rfl⟩,λ t _,rfl,λ r t h a b c,(c.symm : t = r).trans h,_⟩,
  intro v, cases v ff rfl
end

-- 两个对象同三边，但直角判定不同。
theorem need_transport :
    construct no_sss ∧ forward no_sss ∧ recognize no_sss ∧ ¬ backward no_sss :=
begin
  refine ⟨λ t,⟨tt,rfl,rfl,rfl⟩,λ t _,rfl,λ _ _ e,e,_⟩,
  intro v, cases v ff rfl
end

-- 辅助图本身不满足正向等式，因而无法在它上面调用 I.47。
theorem need_forward :
    construct no_pyth ∧ recognize no_pyth ∧ transport no_pyth ∧ ¬ backward no_pyth :=
begin
  refine ⟨λ t,⟨tt,rfl,rfl,rfl⟩,λ _ _ e,e,_,_⟩,
  { intros r t h a b c, cases r; cases t; cases c; exact h },
  { intro v, cases v ff rfl }
end

-- 即使两边都确有分割，合计相同也不反推这两块各自相同。
theorem lost_partition :
  (25 = 10+15) ∧ (25 = 9+16) ∧ (10:ℕ) ≠ 9 ∧ (15:ℕ) ≠ 16 :=
⟨rfl,rfl,dec_trivial,dec_trivial⟩
def twice_square (n : ℕ) := n*n+n*n

-- 以半单位记面积时，正方形数值仍随自然数边长严格增加。
theorem grows (x y : ℕ) (h : x < y) : twice_square x < twice_square y :=
begin
  have m : ∀ k, x*k ≤ y*k,
  { intro k, induction k with k ih,
    { exact nat.le_refl 0 },
    { rw [nat.mul_succ, nat.mul_succ],
      exact nat.add_le_add ih (nat.le_of_lt h) } },
  have p : 0 < y := nat.lt_of_le_of_lt (nat.zero_le x) h,
  have q : y*x < y*(x+1) := nat.lt_add_of_pos_right p,
  have a : ∀ k, y*(x+1) ≤ y*((x+1)+k),
  { intro k, induction k with k ih,
    { exact nat.le_refl _ },
    { exact nat.le_trans ih (nat.le_add_right _ _) } },
  cases nat.le.dest (h : x+1 ≤ y) with k e,
  have b : y*(x+1) ≤ y*y := (congr_arg (λ r, y*r) e) ▸ a k,
  have c := nat.lt_of_le_of_lt (m x) (nat.lt_of_lt_of_le q b),
  exact nat.add_lt_add c c
end

def numbers : frame bool ℕ ℕ :=
⟨λ _,3, λ _,4, λ t, if t = tt then 5 else 6, pos, twice_square, nat.add⟩

-- 只以三四五和三四六两份数据作表。四个桥梁都成立，且两方向都非全域空真。
theorem table :
  construct numbers ∧ forward numbers ∧ recognize numbers ∧ transport numbers ∧
    numbers.right tt ∧ ¬ numbers.right ff :=
begin
  refine ⟨λ _,⟨tt,rfl,rfl,rfl⟩,_,_,_,rfl,_⟩,
  { intros t h, cases t, { cases h }, { exact rfl } },
  { intros x y e, change twice_square x = twice_square y at e, cases nat.lt_trichotomy x y with lt other,
    { have p := grows x y lt, rw [e] at p, exact false.elim (nat.lt_irrefl _ p) },
    { cases other with eqn gt,
      { exact eqn },
      { have p := grows y x gt, rw [e] at p, exact false.elim (nat.lt_irrefl _ p) } } },
  { intros s t h a b c, cases s; cases t; cases c; exact h },
  { intro e, cases e }
end

def pieces (x : layout ℕ) :=
  (numbers.sq (numbers.c tt) = x.l+x.r) ∧
  (x.l = x.u+x.u ∧ numbers.sq (numbers.a tt) = x.v+x.v) ∧
  (x.r = x.w+x.w ∧ numbers.sq (numbers.b tt) = x.z+x.z)
def matched (x : layout ℕ) := x.u = x.v ∧ x.w = x.z

-- 即使正逆已证、四个倍积关系和分割总量均有，仍可给出配得上和配不上的两张材料表。
theorem two_layouts :
  (∀ t, numbers.right t ↔ equation numbers t) ∧
  (∃ x, pieces x ∧ matched x) ∧ (∃ y, pieces y ∧ ¬ matched y) :=
begin
  have r := table.2.2.2.1,
  have p := table.2.1,
  have v := converse numbers table.1 p table.2.2.1 r,
  refine ⟨λ t,⟨p t,v t⟩,
    ⟨⟨18,32,9,9,16,16⟩,⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,
    ⟨20,30,10,9,15,16⟩,⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩,_⟩,
  intro m, exact lost_partition.2.2.1 m.1
end
end LL3M77

/-
LL3-M78 | 长度不可公度，平方却可以
局部 -
边界 1609
对读 1587 1603 1605 1607
复查 -
论题 §231 并提不可公度性和无理性，但没有指名某个数。研究者选择正方形的对角线和边作检验，比较长度、正方形面积与称名规则。面积比为二，是否存在一对正整数，其平方的比也为二？
解释 以 m、n 记按同一长度单位计量得到的自然数。需要的等式是 m² 等于 n² 的两倍，且 n 为正。对面积单位，只需要一个自然数等于另一个的两倍。两处所用单位种类不同。
结论 对自然数，从平方为偶数可推出原数为偶数。若长度方程在正分母下有解，分子分母都能减半得到分母严格更小的解。故没有这样的整数比。面积比却直接有 2 和 1 这一见证。
见证 证明用自然数强归纳，没有预设两数互素。零和零确实满足长度方程，所以正分母条件不可漏写。另证这就是方程唯一的自然数解。
译读 《几何原本》卷十首组定义 2、3 区分按长度可公度与仅按平方可公度。给定一条基准线，按该定义，后者也在有理线之列。现代所谓无理的长度比同这里的线段分类不可直接互换。
留白 已假设所选几何情形给出二比一的面积关系，且有共同长度单位须导出所列方程。代码没有构造实数、重建卷十或证明知性必须越界。Vernünftigkeit 的哲学意义不可从奇偶性推出。
-/
namespace LL3M78
def twice (x : ℕ) := x+x

-- 对自然数，两倍相同可约掉倍数。
theorem cancel (x y : ℕ) (h : twice x = twice y) : x = y :=
begin
  unfold twice at h,
  cases nat.lt_trichotomy x y with a b,
  { have z := nat.add_lt_add a a, rw [h] at z, exact false.elim (nat.lt_irrefl _ z) },
  { cases b with c d, { exact c },
    { have z := nat.add_lt_add d d, rw [h] at z, exact false.elim (nat.lt_irrefl _ z) } }
end

-- 偶数不会等于任一偶数的后继。
theorem different (x y : ℕ) : twice x ≠ twice y + 1 :=
begin
  intro h, unfold twice at h,
  cases nat.lt_trichotomy x y with a b,
  { have m := nat.lt_trans (nat.add_lt_add a a) (nat.lt_succ_self _),
    rw [h] at m, exact nat.lt_irrefl _ m },
  { cases b with c d,
    { subst y, have t : x+x < x+x+1 := nat.lt_succ_self _, rw [← h] at t, exact nat.lt_irrefl _ t },
    { have k : y+y+1 < (y+1)+(y+1),
      { rw [nat.succ_add], exact nat.lt_succ_self _ },
      have m := nat.lt_of_lt_of_le k (nat.add_le_add d d),
      rw [h] at m, exact nat.lt_irrefl _ m } }
end

-- 对每个自然数都给出一半，并明确是否余一。
theorem parity (n : ℕ) : (∃ k, n = twice k) ∨ (∃ k, n = twice k + 1) :=
begin
  induction n with n ih,
  { exact or.inl ⟨0,rfl⟩ },
  { cases ih with a b,
    { cases a with x p, subst n, exact or.inr ⟨x,rfl⟩ },
    { cases b with y p, subst n, left, refine ⟨y+1,_⟩, unfold twice,
      rw [nat.succ_add], exact rfl } }
end

-- 仅由乘法递推和加法恒等式推出一侧的分配律。
theorem add_left (a b c : ℕ) : (a+b)*c = a*c+b*c :=
begin
  induction c with c ih, { exact rfl },
  rw [nat.mul_succ, nat.mul_succ, nat.mul_succ, ih,
    nat.add_assoc, nat.add_left_comm (b*c), ← nat.add_assoc]
end

-- 另一侧的分配律同样逐次归纳。
theorem add_right (a b c : ℕ) : a*(b+c) = a*b+a*c :=
begin
  induction c with c ih, { exact rfl },
  rw [nat.add_succ,nat.mul_succ,nat.mul_succ,ih,nat.add_assoc]
end

-- 一偶数的平方是其一半平方的四倍。
theorem square_even (a : ℕ) : twice a * twice a = twice (twice (a*a)) :=
begin
  unfold twice, rw [add_left, add_right]
end

-- 一奇数的平方为相邻两数之积的四倍再加一，这里交叉项分开书写。
theorem square_odd (a : ℕ) :
  (twice a + 1)*(twice a + 1) = twice (twice (a*a)+twice a) + 1 :=
begin
  have one : ∀ x : ℕ, 1*x = x,
  { intro x, induction x with n h, { exact rfl }, { rw [nat.mul_succ,h] } },
  rw [nat.mul_succ,add_left,one,square_even],
  let t := twice (a*a), let u := twice a,
  change (t+t+u)+(u+1) = (t+u+(t+u))+1,
  have move : t+t+u = t+u+t,
  { rw [nat.add_assoc t t u,nat.add_assoc t u t,nat.add_comm t u] },
  rw [← nat.add_assoc, move, nat.add_assoc (t+u) t u]
end

-- 平方既是偶数便不能来自奇数。
theorem half (m n : ℕ) (e : m*m = twice n) : ∃ k, m = twice k :=
begin
  cases parity m with a b, { exact a },
  cases b with k h, subst m, rw [square_odd] at e,
  exact false.elim (different _ _ e.symm)
end

-- 两次除以二，得到同一方程的一对新解。
theorem shrink (m n : ℕ) (e : m*m = twice (n*n)) :
  ∃ p q, m = twice p ∧ n = twice q ∧ p*p = twice (q*q) :=
begin
  cases half _ _ e with p a, subst m, rw [square_even] at e,
  have b := (cancel _ _ e).symm,
  cases half _ _ b with q c, subst n, rw [square_even] at b,
  exact ⟨p,q,rfl,rfl,(cancel _ _ b).symm⟩
end

-- 分母为正，半数就严格更小，用强归纳排除正分母下的一切解。
theorem descent (n : ℕ) : 0 < n → ∀ m, m*m ≠ twice (n*n) :=
begin
  induction n using nat.strong_induction_on with n ih,
  intros h m e,
  cases shrink m n e with p z, cases z with q k,
  have a := k.2.1, subst n,
  cases nat.eq_zero_or_pos q with b c,
  { subst q, exact nat.lt_irrefl 0 h },
  { exact ih q (nat.lt_add_of_pos_right c) c p k.2.2 }
end

-- 全部自然数解中只剩零对。
theorem only_zero (m n : ℕ) : m*m = twice (n*n) ↔ m = 0 ∧ n = 0 :=
begin
  split,
  { intro e, cases nat.eq_zero_or_pos n with a b,
    { subst n, cases m with k,
      { exact ⟨rfl,rfl⟩ }, { cases e } },
    { exact false.elim (descent n b m e) } },
  { intro h, cases h with a b, subst m, subst n, exact rfl }
end

-- 同一个二比一，作为面积的整数比有见证，作为长度的平方整数比没有见证。
theorem distinguish :
  (∃ a b : ℕ, 0 < b ∧ a = twice b) ∧ ¬ (∃ m n : ℕ, 0 < n ∧ m*m = twice (n*n)) :=
begin
  refine ⟨⟨2,1,nat.zero_lt_succ _,rfl⟩,_⟩,
  intro e, cases e with m z, cases z with n h, exact descent n h.1 m h.2
end
end LL3M78

/-
LL3-M79 | 曲线的代数定义在哪些条件下也是几何定理
局部 -
边界 -
对读 1595 1603 1609
复查 1605
论题 §231 先说曲线的代数定义在几何进程中是定理。作者未指定哪条曲线。研究者另取抛物线，检查从到焦点和到准线等距、到代数式、再读回等距的两向推导，尤其检验轴向符号与退化参数。
解释 在同一单位的格点上，焦点为 (a,0)，准线横坐标为负 a。x 和 y 记坐标的绝对值。先分横坐标在原点右侧或左侧。使用给定的直角距离平方关系。等距时准线距离本身必须为焦距方程提供数值，不先假定所有平方根都是整数。
结论 非负横坐标处，等距恰要求 y² 等于 a 乘 x 的四倍。负横坐标处，若 a 正则不能等距。轴向条件不可用横坐标的绝对值掩去。非正分支的全部解满足 y 为零，且 x 或 a 为零。若 a 为零，焦点落在准线上，等距条件退化为横轴。
见证 参数一时，横坐标一、高二的点通过，横坐标负一、高二的点不通过。参数零时可取横坐标正二与负二、高零。简化的方程失去方向时会接受错误点。
译读 定义与定理说的是一个表达式在不同论证次序中的职务。以几何判准起步，等式是要推出的结论。先用等式筛点时，反向证明才告诉我们筛出的点确有何种距离性质。
留白 局限于给定单位的格点，用非负整数登记距离的绝对值和轴向分支。不声称已构造欧氏实平面或证明所有曲线都能由代数方程定义。例子的选择没有文本上的归属要求。
-/
namespace LL3M79
def twice (n : ℕ) := n+n
def four (n : ℕ) := twice (twice n)
def gap (a x d : ℕ) := a+d = x ∨ x+d = a
def east (a x y : ℕ) :=
  ∃ d, gap a x d ∧ ∃ t, t = a+x ∧ t*t = d*d+y*y
def west (a x y : ℕ) :=
  ∃ d, gap a x d ∧ ∃ t, t = d ∧ t*t = (a+x)*(a+x)+y*y

-- 总有非负的坐标差。
theorem apart (a x : ℕ) : ∃ d, gap a x d :=
begin
  cases @nat.le_total a x with b c,
  { cases nat.le.dest b with d h, exact ⟨d,or.inl h⟩ },
  { cases nat.le.dest c with d h, exact ⟨d,or.inr h⟩ }
end

-- 仅由加法重排消去同一加项。
theorem cancel (a u v : ℕ) (h : a+u = a+v) : u = v :=
begin
  cases nat.lt_trichotomy u v with p q,
  { have z := nat.add_lt_add_left p a, rw [h] at z, exact false.elim (nat.lt_irrefl _ z) },
  { cases q with e m, { exact e },
    { have z := nat.add_lt_add_left m a, rw [h] at z, exact false.elim (nat.lt_irrefl _ z) } }
end

-- 和乘一个数等于两项各乘所得之和。
theorem distribute (a b c : ℕ) : (a+b)*c = a*c+b*c :=
begin
  induction c with c ih, { exact rfl },
  rw [nat.mul_succ,nat.mul_succ,nat.mul_succ,ih,
    nat.add_assoc,nat.add_left_comm (b*c),← nat.add_assoc]
end

-- 在自然数的递推定义中导出乘法交换。
theorem swap (a b : ℕ) : a*b = b*a :=
begin
  have one : 1*a = a,
  { induction a with n ih, { exact rfl }, { rw [nat.mul_succ,ih] } },
  induction b with b ih,
  { exact (nat.zero_mul a).symm },
  { change a*(b+1)=(b+1)*a, rw [distribute,one,nat.mul_succ,ih] }
end

-- 两倍和四倍均保持加法。
theorem scaling (a b : ℕ) :
  twice (a+b) = twice a + twice b ∧ four (a+b) = four a + four b :=
begin
  have add : ∀ x y, twice (x+y) = twice x + twice y,
  { intros x y, unfold twice,
    rw [nat.add_assoc x y, nat.add_left_comm y x, ← nat.add_assoc] },
  exact ⟨add a b, (congr_arg twice (add a b)).trans (add _ _)⟩
end

-- 展开一项为另外一项加上间隔时的平方关系。
theorem expand (a d : ℕ) :
  (a+(a+d))*(a+(a+d)) = d*d + four (a*(a+d)) :=
begin
  have l : ∀ u v w : ℕ, u*(v+w) = u*v+u*w,
  { intros u v w, rw [swap u,distribute,swap v,swap w] },
  have e : (a+a)*(a+a) = four (a*a),
  { rw [distribute,l], exact rfl },
  have h : (a+a)*d = twice (a*d) := distribute a a d,
  rw [← nat.add_assoc,distribute,l (a+a) (a+a) d,l d (a+a) d,e,swap d (a+a),h,l a a d,(scaling _ _).2],
  let t := four (a*a), let u := twice (a*d), let w := d*d,
  change (t+u)+(u+w) = w+(t+(u+u)),
  rw [← nat.add_assoc, nat.add_comm _ w,nat.add_assoc t u u]
end

-- 不论横坐标在焦点的哪一边，同一个公式消去绝对差。
theorem square (a x d : ℕ) (h : gap a x d) :
  (a+x)*(a+x) = d*d + four (a*x) :=
begin
  cases h with f g, { subst x, exact expand a d },
  { rw [nat.add_comm a x,swap a x], subst a, exact expand x d }
end

-- 非负横坐标处严格给出两个方向。回读时构造的公共距离就是 a+x。
theorem equation (a x y : ℕ) : east a x y ↔ y*y = four (a*x) :=
begin
  split,
  { intro z, cases z with d h, cases h.2 with t b, cases b with u v, subst t,
    exact cancel _ _ _ (v.symm.trans (square _ _ _ h.1)) },
  { intro z, cases apart a x with d h, refine ⟨d,h,a+x,rfl,_⟩,
    rw [square _ _ _ h,z] }
end

-- 焦点与准线分开时，严格负的横坐标不可能等距。
theorem direction (a x y : ℕ) (p : 0 < a) (q : 0 < x) :
    ¬ west a x y :=
begin
  intro z, cases z with d h, cases h.2 with t b, cases b with u v, subst t,
  have pos : 0 < a*x,
  { cases x with k,
    { exact false.elim (nat.lt_irrefl 0 q) },
    { exact nat.lt_of_lt_of_le p (nat.le_add_left _ _) } },
  have k : 0 < twice (a*x) := nat.lt_of_lt_of_le pos (nat.le_add_right _ _),
  have k' : 0 < four (a*x) := nat.lt_of_lt_of_le k (nat.le_add_right _ _),
  rw [square _ _ _ h.1] at v,
  have e : d*d < d*d + four (a*x) + y*y :=
    nat.lt_of_lt_of_le (nat.lt_add_of_pos_right k') (nat.le_add_right _ _),
  rw [← v] at e, exact nat.lt_irrefl _ e
end

-- 若忽略轴向，两点在以绝对值写的方程上相同，等距判定却不同。
theorem sign : east 1 1 2 ∧ 2*2 = four (1*1) ∧ ¬ west 1 1 2 :=
⟨(equation _ _ _).mpr rfl,rfl,direction 1 1 2 (nat.zero_lt_succ _) (nat.zero_lt_succ _)⟩

-- 退化时一整条横轴都等距，方向排除不再成立。
theorem degenerate (x : ℕ) : east 0 x 0 ∧ west 0 x 0 :=
begin
  refine ⟨(equation _ _ _).mpr _,⟨x,or.inl (nat.zero_add x),x,rfl,_⟩⟩,
  { rw [nat.zero_mul x], exact rfl },
  { rw [nat.zero_add], exact rfl }
end
-- 自然数平方仅在原数为零时为零。
theorem zero (n : ℕ) (e : n*n = 0) : n = 0 :=
begin
  cases n with k, { exact rfl }, { cases e }
end

-- 当焦点到原点的距离为零时，右支只余横轴。
theorem east_zero (x y : ℕ) : east 0 x y ↔ y = 0 :=
begin
  split,
  { intro h, have e := (equation _ _ _).mp h,
    rw [nat.zero_mul x] at e, exact zero y e },
  { intro h, subst y, exact (degenerate x).1 }
end

-- 横坐标非正的分支也给出等价式，包括在原点、参数为零、两者同时为零。
theorem west_exact (a x y : ℕ) :
  west a x y ↔ y = 0 ∧ (a = 0 ∨ x = 0) :=
begin
  split,
  { intro e, have k : a = 0 ∨ x = 0,
    { cases nat.eq_zero_or_pos a with m n, { exact or.inl m },
      cases nat.eq_zero_or_pos x with s t, { exact or.inr s },
      exact false.elim (direction a x y n t e) },
    refine ⟨_,k⟩,
    cases e with d h, cases h.2 with t b, cases b with u v, subst t,
    have p : a*x = 0,
    { cases k with i j, { subst a, exact nat.zero_mul x }, { subst x, exact rfl } },
    rw [square _ _ _ h.1,p] at v,
    exact zero y (cancel (d*d) _ 0 v.symm) },
  { intro h, cases h with e k, subst y, cases k with i j,
    { subst a, exact (degenerate x).2 },
    { subst x, exact ⟨a,or.inr (nat.zero_add _),a,rfl,rfl⟩ } }
end
end LL3M79

/-
LL3-M80 | 从一个所见与从一条普遍规定，何时得到同一对照
局部 -
边界 1645
对读 1587 1591 1595 1643 1649 1651
复查 -
论题 §238 先按直接的有和普遍性把有限认识的两种开端分开，再说逻辑的开端兼有两面。若仍只用有限认识中的事例与特征来试，给定一个事例和它的一项普遍规定，能据两边各自起步而取得同一个范围与同一组规定吗？
解释 R x f 表示事例 x 有规定 f。从 x 收齐它的规定，回看所有具有这些规定的事例。从 f 收齐有此规定的事例，再找它们共有的规定。以事例范围与规定范围上分别逐项一致为判准。这里不让 x 和 f 变成同一类型。
结论 两种出发点在任意一边给出相同的范围，恰要求 x 有 f，并且 x 的每一项规定都是有 f 者的共有规定。此时在另一边的范围也同。要每个事例都有这样的单项开端，恰须每个事例的全部规定中都有一项在当前范围内足以推出其余。
见证 三个事例与三项标志，各事例恰缺同号的一个标志。每个事例都有可用标志，每项标志都有事例，但没有一对能充当同一开端。在按自然数层级包含的例子中，每一个事例却有如此一项。
译读 这里把第一个开端近似为一个直接事例，第二个开端近似为一项普遍规定。上文分析和综合的次序见 §231。逻辑开端的直接性不等于经验个体的既有属性。
留白 若允许加入新定义，用若干规定的合取另作一个新标志，结论会改变。此处未证明逻辑本身是有而又是普遍者，也未把思辨方法的两个方面归为经验分类的两条路径。
-/
namespace LL3M80
variables {X F : Type} (R : X → F → Prop)
def from_case (x y : X) := ∀ g, R x g → R y g
def from_mark (f g : F) := ∀ y, R y f → R y g
def same_cases (x : X) (f : F) := ∀ y, from_case R x y ↔ R y f
def same_marks (x : X) (f : F) := ∀ g, R x g ↔ from_mark R f g
def base (x : X) (f : F) := R x f ∧ ∀ y g, R y f → R x g → R y g

-- 从范围相合恢复标志实际在场，以及全体所含规定的继承。
theorem by_case (x : X) (f : F) : same_cases R x f ↔ base R x f :=
begin
  split,
  { intro h, exact ⟨(h x).mp (λ g p,p),λ y g a b,(h y).mpr a g b⟩ },
  { intro p, exact λ y,⟨λ h,h f p.1,λ a g b,p.2 y g a b⟩ }
end

-- 从规定相合同样可以恢复这两项条件。
theorem by_mark (x : X) (f : F) : same_marks R x f ↔ base R x f :=
begin
  split,
  { intro h, exact ⟨(h f).mpr (λ _ p,p),λ y g a b,(h g).mp b y a⟩ },
  { intro p, exact λ g,⟨λ b y a,p.2 y g a b,λ h,h x p.1⟩ }
end

-- 两种范围上的检验在这套往返读法中相互蕴涵。
theorem two_sides (x : X) (f : F) : same_cases R x f ↔ same_marks R x f :=
(by_case R x f).trans (by_mark R x f).symm

-- 每项都存在合适的单个标志，恰须所具规定中存在能推出其余的一个。
theorem strongest :
    (∀ x, ∃ f, same_cases R x f ∧ same_marks R x f) ↔
    (∀ x, ∃ f, R x f ∧ ∀ g, R x g → from_mark R f g) :=
begin
  split,
  { intros e x, cases e x with f p,
    exact ⟨f, ((by_case R x f).mp p.1).1, λ g,(p.2 g).mp⟩ },
  { intros e x, cases e x with f p, have t : base R x f := ⟨p.1,λ y g a b,p.2 g b y a⟩,
    exact ⟨f,(by_case R x f).mpr t,(by_mark R x f).mpr t⟩ }
end

inductive item | a | b | c
open item
def next : item → item
| a := b
| b := c
| c := a

def diff (x y : item) := x ≠ y

-- 每项都有另一个、第三个不同的标志，分别提供例子与反例。
theorem others (x : item) :
  diff x (next x) ∧ diff x (next (next x)) ∧ diff (next x) (next (next x)) :=
begin
  cases x; repeat { split }; intro e; cases e
end

-- 逐项有见证还远远不够。假定取得共同开端，即可找到另一事例推翻它。
theorem triangle :
    (∀ x, ∃ f, diff x f) ∧ (∀ f, ∃ x, diff x f) ∧
    (∀ x f, ¬ same_cases diff x f) :=
begin
  refine ⟨λ x,⟨_,(others x).1⟩,λ f,⟨next f,λ h,(others f).1 h.symm⟩,_⟩,
  intros x f e,
  have k := (by_case diff x f).mp e,
  have d : ∀ z, diff x z → ¬ ¬ z = f := λ z a t, k.2 z z t a rfl,
  exact d _ (others x).1 (λ u, d _ (others x).2.1
    (λ v, (others x).2.2 (u.trans v.symm)))
end

-- 每级具有不高于本级的规定时，本级编号自身就足以推出各项。
theorem layers : ∀ x : ℕ, ∃ f, same_cases (λ i j : ℕ, j ≤ i) x f ∧
                                  same_marks (λ i j : ℕ, j ≤ i) x f :=
(strongest _).mpr (λ x,⟨x,nat.le_refl _, λ g a y b,nat.le_trans a b⟩)
end LL3M80

/-
LL3-M81 | 原已包含、可以说出、已经明示
局部 -
边界 -
对读 1587 1591 1645 1649 1663
复查 1651
论题 §239 说进展只设定已经内含的，而区别先前又没有被设定。把内含解释为完全由旧规定确定时，未被设定指没有现成的单项名称，还是用原来的任何有限表达式都说不出？这两个读法有多大差异？
解释 每个对象在旧规定上有一列两值读数。内含指逐项读数完全相同的对象对新区别必同判。明名指已有一个单独读数恰表示该区别。可表达允许用有限的判值、合取、析取和否定式。下面先在有穷的读数列和列全各种读数的代表册上讨论。
结论 可表达必内含。若旧列有限、各个实际出现的读数组合均有代表且新区别可判，内含也必可表达，证明逐行造出表达式。既内含又没有单项明名仍有实例。若旧列有无界编号，内含可以连有限可表达都不保证。
见证 两列记录上的相异是可合成的，单独任一列却不表达它。在任意长的列上，判定所有位置都为假由全部旧规定确定，而任何有限式都漏看更远处的一位。把该位改为真即可。
译读 enthalten、gesetzt 分别取“已内含”“已设定”。单项明名和已有有限表达都是对设定所作的试译。层次区分能解释两种称法怎样相容，原文并未用有限表达式定义设定。
留白 本试验另有很强的外部假设，即有一个足以判断新区别的立场以及材料范围。由外部逐一写出表达式，没有说明区别何以在原规定自身发生，更未由此证明对开端的否定。
-/
namespace LL3M81
inductive form (I : Type)
| yes : form
| no : form
| atval : I → bool → form
| neg : form → form
| both : form → form → form
| either : form → form → form
open form

variables {X I : Type} (V : X → I → bool) (P : X → Prop)
def val (x : X) : form I → Prop
| yes := true
| no := false
| (atval i b) := V x i = b
| (neg p) := ¬ val p
| (both p q) := val p ∧ val q
| (either p q) := val p ∨ val q

def same (x y : X) := ∀ i, V x i = V y i
def within := ∀ x y, same V x y → (P x ↔ P y)
def named := ∃ i, ∀ x, V x i = tt ↔ P x
def expressed := ∃ p, ∀ x, val V x p ↔ P x

-- 逐项相同的读数保证任何旧表达式都同答。
theorem agrees (x y : X) (h : same V x y) (p : form I) :
    val V x p ↔ val V y p :=
begin
  induction p with i b q j q r j k q r j k,
  { exact iff.rfl }, { exact iff.rfl },
  { change V x i = b ↔ V y i = b, rw [h] },
  { exact not_congr j }, { exact and_congr j k }, { exact or_congr j k }
end

-- 可表达者必内含。
theorem necessary : expressed V P → within V P :=
begin
  intro z, cases z with p h, intros x y e,
  exact (h x).symm.trans ((agrees V x y e p).trans (h y))
end

def row (x : X) : list I → form I
| [] := yes
| (i::l) := both (atval i (V x i)) (row l)

-- 给代表的每个受查位置写一个取值要求。逐项满足恰好通过这一行。
theorem row_ok (x y : X) (l : list I) :
    val V y (row V x l) ↔ (∀ i, i ∈ l → V y i = V x i) :=
begin
  induction l with i l ih,
  { exact ⟨λ _ i e,by cases e, λ _,trivial⟩ },
  { split,
    { intros h j m, cases list.eq_or_mem_of_mem_cons m with e k,
      { subst j, exact h.1 }, { exact ih.mp h.2 j k } },
    { intro h, exact ⟨h i (list.mem_cons_self _ _),ih.mpr (λ j m,h j (list.mem_cons_of_mem _ m))⟩ } }
end

def build (d : ∀ x, decidable (P x)) (l : list I) : list X → form I
| [] := no
| (x::xs) := @ite _ (P x) (d x) (either (row V x l) (build xs)) (build xs)

-- 取所有正例代表的行式的析取，准确接受与某个正例逐项相同的对象。
theorem build_ok (d : ∀ x, decidable (P x)) (l : list I) (all : ∀ i, i ∈ l)
    (y : X) (rs : list X) :
    val V y (build V P d l rs) ↔ ∃ x, x ∈ rs ∧ P x ∧ same V y x :=
begin
  have r : ∀ x, val V y (row V x l) ↔ same V y x,
  { intro x, apply (row_ok V x y l).trans, exact ⟨λ h i,h i (all i),λ h i _,h i⟩ },
  induction rs with x xs ih,
  { split, { intro z, cases z }, { intro z, cases z with t u, cases u.1 } },
  { rw [build],
    cases h : d x with n a,
    { split,
      { intro b, cases ih.mp b with t u,
        exact ⟨t,list.mem_cons_of_mem _ u.1,u.2⟩ },
      { intro z, cases z with t u, cases list.eq_or_mem_of_mem_cons u.1 with e m,
        { subst t, exact false.elim (n u.2.1) },
        { exact ih.mpr ⟨t,m,u.2⟩ } } },
    { split,
      { intro b, cases b with b c,
        { exact ⟨x,list.mem_cons_self _ _,a,(r x).mp b⟩ },
        { cases ih.mp c with t u, exact ⟨t,list.mem_cons_of_mem _ u.1,u.2⟩ } },
      { intro z, cases z with t u, cases list.eq_or_mem_of_mem_cons u.1 with e m,
        { subst t, exact or.inl ((r x).mpr u.2.2) },
        { exact or.inr (ih.mpr ⟨t,m,u.2⟩) } } } }
end

-- 只需列全读数组合的代表，对象总体本身可以无限。
theorem finite (d : ∀ x, decidable (P x)) (l : list I) (all : ∀ i, i ∈ l)
    (rs : list X) (reps : ∀ y, ∃ x, x ∈ rs ∧ same V y x) :
  within V P ↔ expressed V P :=
begin
  refine ⟨_, necessary V P⟩,
  intro h, refine ⟨build V P d l rs,_⟩, intro y,
  apply (build_ok V P d l all y rs).trans, split,
  { intro z, cases z with x u, exact (h y x u.2.2).mpr u.2.1 },
  { intro p, cases reps y with x u, exact ⟨x,u.1,(h y x u.2).mp p,u.2⟩ }
end

def col (x : bool × bool) (i : bool) := if i = ff then x.1 else x.2
def differs (x : bool × bool) := x.1 ≠ x.2
def xor' : form bool :=
  either (both (atval ff ff) (atval tt tt)) (both (atval ff tt) (atval tt ff))

-- 相异这一判定可用两项合成，没有一个既有的单项正名。
theorem novel :
    expressed col differs ∧ within col differs ∧ ¬ named col differs :=
begin
  have p : expressed col differs,
  { refine ⟨xor',_⟩, intro x, cases x with a b, cases a; cases b,
    { split,
      { intro h, cases h with t u, cases t.2, cases u.1 },
      { intro n, exact false.elim (n rfl) } },
    { exact ⟨λ _ e, bool.no_confusion e,λ _,or.inl ⟨rfl,rfl⟩⟩ },
    { exact ⟨λ _ e, bool.no_confusion e,λ _,or.inr ⟨rfl,rfl⟩⟩ },
    { split,
      { intro h, cases h with t u, cases t.1, cases u.2 },
      { intro n, exact false.elim (n rfl) } } },
  refine ⟨p, necessary _ _ p,_⟩, intro n, cases n with i h, cases i,
  { exact (h (tt,tt)).mp rfl rfl }, { exact (h (tt,tt)).mp rfl rfl }
end

def cap : form ℕ → ℕ
| yes := 0
| no := 0
| (atval i b) := i+1
| (neg p) := cap p
| (both p q) := cap p + cap q
| (either p q) := cap p + cap q

def obs (x : ℕ → bool) := x
def silent (x : ℕ → bool) := ∀ i, x i = ff

-- 每个有限式用到的位置都低于一个可直接从式子算出的界。
theorem bounded (x y : ℕ → bool) (p : form ℕ) :
    (∀ i, i < cap p → x i = y i) → (val obs x p ↔ val obs y p) :=
begin
  induction p with i b q j q r j k q r j k; intro h,
  { exact iff.rfl }, { exact iff.rfl },
  { change x i = b ↔ y i = b, rw [h i (nat.lt_succ_self _)] },
  { exact not_congr (j h) },
  { exact and_congr (j (λ i a,h i (nat.lt_of_lt_of_le a (nat.le_add_right _ _))))
      (k (λ i a,h i (nat.lt_of_lt_of_le a (nat.le_add_left _ _)))) },
  { exact or_congr (j (λ i a,h i (nat.lt_of_lt_of_le a (nat.le_add_right _ _))))
      (k (λ i a,h i (nat.lt_of_lt_of_le a (nat.le_add_left _ _)))) }
end

-- 读数无界时，全部读数确已确定一项区别，仍可能没有任何有限式。
theorem not_finite : within obs silent ∧ ¬ expressed obs silent :=
begin
  split,
  { intros x y h, exact ⟨λ u i,(h i).symm.trans (u i),λ v i,(h i).trans (v i)⟩ },
  intro e, cases e with p h,
  let z : ℕ → bool := λ _, ff,
  let w : ℕ → bool := λ i, if i = cap p then tt else ff,
  have a : ∀ i, i < cap p → z i = w i,
  { intros i b, have n : i ≠ cap p,
    { intro c, subst i, exact nat.lt_irrefl _ b },
    exact (if_neg n).symm },
  have r := (h w).mp ((bounded z w p a).mp ((h z).mpr (λ _, rfl))),
  have t : w (cap p) = tt := if_pos rfl,
  cases (t.symm.trans (r _))
end
end LL3M81

/-
LL3-M82 | 两端作为环节保留时，哪些区别还有读法
局部 -
边界 1663
对读 655 831 1165 1173 1191 1649 1655
复查 1659
论题 §241 要区别在双向运动中得到其权利。§242 写两端已扬弃，又明说同时保存。若不要求原形式逐字重现，只要求各自在指定意义上仍能作原来的区分，哪些联合方式会抹掉一侧的区分？
解释 用 A、B 两域记两边。E、F 是各自认作无差别的等价关系。R 指定在统一读法中哪些跨边位置必须同判。可保留的判断只要求在本边等价位置同真同假。保留一侧指每个这样的判断都能配上另一侧的判断，且凡 R 所联均同判。
结论 两侧的每个判断各可延伸，恰要求任意两组对应在一边等价当且仅当在另一边等价。此时若一对跨边位置在所有合法合读下都同判，就可找到一组 R 的对应，两端分别同这两个位置等价。两侧各可延伸，仍不等于两份预定判断可以任意拼合。
见证 左侧两个记号被要求同一个右侧记号同判。若左侧原可区分这两个记号，便只保住右侧的判断。若左侧本就只按同一类看，则两边都能保住。反之若任意两份预定判断都能拼合，R 其实没有任何对应。
译读 zugleich als aufbewahrte 暂作“同时也是保存着的”。保留的是在各自给定的等价意义下作区别的能力。把跨边的同判写入 R，刻意不把两个领域混作同一类型。
留白 原文没有给出 E、F 和 R。这是对保存一义的局部试验。等价类之间的匹配不产生扬弃的根据，也没有重构矛盾的消解、否定之否定或回到绝对开端。
-/
namespace LL3M82
variables {A B : Type} (E : A → A → Prop) (F : B → B → Prop) (R : A → B → Prop)

def steady (P : A → Prop) := ∀ a b, E a b → (P a ↔ P b)
def agrees (P : A → Prop) (Q : B → Prop) := ∀ x y, R x y → (P x ↔ Q y)
def keep := ∀ P, steady E P → ∃ Q, steady F Q ∧ agrees R P Q
def compatible := ∀ x y u v, R x y → R u v → (E x u ↔ F y v)
def across (P : A → Prop) (b : B) := ∃ x y, P x ∧ R x y ∧ F y b

-- 取左侧某一等价类自身为判断。若总能延伸，右侧的同类不能牵合左侧不同的类。
theorem reflects (e : equivalence E) (h : keep E F R)
    (x : A) (y : B) (u : A) (v : B) (a : R x y) (b : R u v) (f : F y v) : E x u :=
begin
  have t : steady E (E x),
  { intros i j ij, exact ⟨λ p,e.2.2 p ij,λ p,e.2.2 p (e.2.1 ij)⟩ },
  cases h (E x) t with Q z,
  exact (z.2 u v b).mpr ((z.1 y v f).mp ((z.2 x y a).mp (e.1 x)))
end

-- 只让有左侧正例相联的那些右侧等价类通过。这个新判断在右侧稳定。
theorem stable (f : equivalence F) (P : A → Prop) : steady F (across F R P) :=
begin
  intros u v a, split,
  { intro j, cases j with x j, cases j with y h,
    exact ⟨x,y,h.1,h.2.1,f.2.2 h.2.2 a⟩ },
  { intro j, cases j with x j, cases j with y h,
    exact ⟨x,y,h.1,h.2.1,f.2.2 h.2.2 (f.2.1 a)⟩ }
end

-- 相合的对应保证这种延伸恰好保留左侧的原判断。
theorem bridge (f : equivalence F) (h : compatible E F R)
    (P : A → Prop) (p : steady E P) : agrees R P (across F R P) :=
begin
  intros x y a, split,
  { intro t, exact ⟨x,y,t,a,f.1 y⟩ },
  { intro j, cases j with u j, cases j with v g,
    exact (p u x ((h u v x y g.2.1 a).mpr g.2.2)).mp g.1 }
end

-- 逐边分别保留全部合法判断，恰好刻画两个等价层次上对应的相合性。
theorem criterion (e : equivalence E) (f : equivalence F) :
  (keep E F R ∧ keep F E (λ y x, R x y)) ↔ compatible E F R :=
begin
  split,
  { intros h x y u v p q,
    exact ⟨reflects F E _ f h.2 y x v u p q,reflects E F _ e h.1 x y u v p q⟩ },
  { intro h, split,
    { intros P p, exact ⟨_,stable F R f P,bridge E F R f h P p⟩ },
    { have d : compatible F E (λ y x, R x y) := λ y x v u p q, (h x y u v p q).symm,
      intros Q q, exact ⟨_,stable E _ e Q,bridge F E _ e d Q q⟩ } }
end

-- 还可以认出全部被迫的跨边同判，并非只有原来逐条写下的 R。
theorem closure (e : equivalence E) (f : equivalence F) (h : compatible E F R)
    (a : A) (b : B) :
  (∀ P Q, steady E P → steady F Q → agrees R P Q → (P a ↔ Q b)) ↔
  ∃ x y, E a x ∧ R x y ∧ F y b :=
begin
  split,
  { intro k, have t : steady E (E a),
    { intros i j ij, exact ⟨λ p,e.2.2 p ij,λ p,e.2.2 p (e.2.1 ij)⟩ },
    exact (k (E a) _ t (stable F R f _) (bridge E F R f h _ t)).mp (e.1 a) },
  { intro z, cases z with x z, cases z with y w, intros P Q p q r,
    exact (p a x w.1).trans ((r x y w.2.1).trans (q y b w.2.2)) }
end

-- 若把分别延伸加强到任取两份判断都相合，任何实际对应都会被排除。
theorem arbitrary :
  (∀ P Q, steady E P → steady F Q → agrees R P Q) ↔ (∀ x y, ¬ R x y) :=
begin
  split,
  { intros h x y r, exact (h (λ _, true) (λ _, false)
      (λ _ _ _,iff.rfl) (λ _ _ _,iff.rfl) x y r).mp trivial },
  { intros h P Q p q x y r, exact false.elim (h x y r) }
end

def all_eq (_ _ : bool) := true
def link (_ : bool) (_ : unit) := true

-- 右侧一个位置对应左侧两个位置，能保留哪一侧取决于准许忽略哪些差别。
theorem collapse :
    ¬ keep eq eq link ∧ keep eq eq (λ y x, link x y) ∧
    (keep all_eq eq link ∧ keep eq all_eq (λ y x, link x y)) :=
begin
  have t : ∀ X : Type, equivalence (@eq X) :=
    λ X,⟨λ _,rfl,λ _ _,eq.symm,λ _ _ _,eq.trans⟩,
  have u : equivalence all_eq := ⟨λ _,trivial,λ _ _ _,trivial,λ _ _ _ _ _,trivial⟩,
  refine ⟨_,_,(criterion all_eq eq link u (t unit)).mpr _⟩,
  { intro h, cases reflects eq eq link (t bool) h ff () tt () trivial trivial rfl },
  { intros Q q, exact ⟨λ _,Q (),λ _ _ _,iff.rfl,λ y x _,by cases y;exact iff.rfl⟩ },
  { intros x y z w a b, cases y, cases w, exact ⟨λ _,rfl,λ _,trivial⟩ }
end
end LL3M82

/-
LL3-M83 | 方法是否由内容决定，要准许哪些转换
局部 -
边界 1667
对读 1165 1635 1655 1663
复查 -
论题 §243 反对把方法当作外在形式。试以一种现代的相容性要求检查“只依内容来办”。如果内容的表达变了而内部关系照旧，办理方法应随之相容。只准重新命名，和还准合并若干表示相同结构的位置，结果一样吗？
解释 先取无结构对象。再设内容含一个内部的后继规则 f，考察方法怎样按 f 和给定点选出一点。用 h 表示改写，要求先后继再改写与先改写再后继一致。方法若与每个这样的 h 相容，称全相容。另试只与其中的单射相容。对象域取可判等的类型。
结论 无结构且允许任意映射时，只能返回输入本身。增加后继结构后，全相容恰好要求方法在每个对象上都用同一个固定次数迭代后继，次数唯一。只与全部单射相容，因而也能经得起改名，仍不能推出这一结论。
见证 遇到走两步回原处的点就留在原处，其他点走一步。此法适应一切保结构的单射。自然数逐次增一要求次数为一，两个符号来回交换时却要求不是一次，故不能给出统一次数。反之零步和一步都是全相容的不同方法。
译读 Seele und Begriff des Inhalts 译“内容的灵魂和概念”。允许何种保结构改写是本次明加的条件。用不同强度的改写检查，仅为说明“来自内容”的一种操作读法需要多少条件。
留白 以一条后继规则作为内容，早已放入一部分方法。全相容也没有选出唯一的方法，只让每个合格方法各有自己的统一次数。若只许有限系统，本证明中自然数的试验就不可照搬。没有把概念的自我认识等同于这样的相容性。
-/
namespace LL3M83

def bare := Π X : Type, X → X

-- 取一个点的类型作代表。无结构时，所有映射下都相容只准原样返回。
theorem identity_only (m : bare)
    (e : ∀ (X Y : Type) (h : X → Y) (x : X), h (m X x) = m Y (h x)) :
    ∀ (X : Type) (x : X), m X x = x :=
λ X x, (e unit X (λ _, x) ()).symm

def method := Π X : Type, decidable_eq X → (X → X) → X → X
def respects (m : method) (X Y : Type) (d : decidable_eq X) (e : decidable_eq Y)
   (f : X → X) (g : Y → Y) (h : X → Y) :=
  ∀ x, h (m X d f x) = m Y e g (h x)
def natural (m : method) :=
  ∀ (X Y : Type) (d : decidable_eq X) (e : decidable_eq Y)
    (f : X → X) (g : Y → Y) (h : X → Y),
    (∀ x, h (f x) = g (h x)) → respects m X Y d e f g h
def restricted (m : method) :=
  ∀ (X Y : Type) (d : decidable_eq X) (e : decidable_eq Y)
    (f : X → X) (g : Y → Y) (h : X → Y),
    (∀ x y, h x = h y → x = y) →
    (∀ x, h (f x) = g (h x)) → respects m X Y d e f g h
def it {X : Type} (f : X → X) (x : X) : ℕ → X
| 0 := x
| (n+1) := f (it n)
def uniform (m : method) (n : ℕ) :=
  ∀ (X : Type) (d : decidable_eq X) (f : X → X) (x : X), m X d f x = it f x n
def choose (m : method) : ℕ := m ℕ (by apply_instance) nat.succ 0

-- 从编号到任意后继轨迹的映射保结构。故在零处选出的编号控制所有起点。
theorem number (m : method) (a : natural m) : uniform m (choose m) :=
begin
  intros X d f x,
  exact (a ℕ X (by apply_instance) d nat.succ f (it f x) (λ _,rfl) 0).symm
end

-- 固定步数可以通过一切保后继的映射。
theorem general (m : method) (n : ℕ) (p : uniform m n) : natural m :=
begin
  intros X Y d e f g h s x, rw [p,p],
  clear p, induction n with k ih, { exact rfl },
  exact (s _).trans (congr_arg g ih)
end

-- 全相容当且仅当有一次数适用于一切类型和内部规则。
theorem criterion (m : method) : natural m ↔ ∃ n, uniform m n :=
⟨λ a,⟨_,number m a⟩,λ u,exists.elim u (general m)⟩

-- 读回编号，证明给定方法的统一次数是唯一的。
theorem unique (m : method) (n : ℕ) (p : uniform m n) : choose m = n :=
begin
  have a : ∀ k, it nat.succ 0 k = k,
  { intro k, induction k with k ih, { exact rfl }, { exact congr_arg nat.succ ih } },
  exact (p ℕ (by apply_instance) nat.succ 0).trans (a n)
end

def test : method := λ X d f x, @ite X (f (f x) = x) (d _ _) x (f x)

-- 走两步回到起点这个条件可由保结构的单射正反检验。
theorem injective_maps : restricted test :=
begin
  intros X Y d e f g h inj s x, unfold test,
  have link : h (f (f x)) = g (g (h x)) := (s _).trans (congr_arg g (s x)),
  cases t : d (f (f x)) x with n a,
  { have b : g (g (h x)) ≠ h x := λ q, n (inj _ _ (link.trans q)),
    cases e (g (g (h x))) (h x) with no yes,
    { exact s x }, { exact false.elim (b yes) } },
  { have b : g (g (h x)) = h x := link.symm.trans (congr_arg h a),
    cases e (g (g (h x))) (h x) with no yes,
    { exact false.elim (no b) }, { exact rfl } }
end

-- 自然数上取一步，在两点交换上守原处，不能以任何统一次数表示。
theorem obstruction : ¬ natural test :=
begin
  intro h, have t := number test h,
  have k : choose test = 1 := rfl, rw [k] at t,
  have bad := t bool (by apply_instance) bnot ff, cases bad
end

def iterate (n : ℕ) : method := λ X d f x, it f x n

-- 全相容只约束选择的形式，零步与一步仍是不同的合格方法。
theorem not_unique :
    natural (iterate 0) ∧ natural (iterate 1) ∧ choose (iterate 0) ≠ choose (iterate 1) :=
begin
  refine ⟨general _ 0 (λ _ _ _ _,rfl),general _ 1 (λ _ _ _ _,rfl),_⟩,
  intro e, cases e
end
end LL3M83

/-
LL3-M84 | 直观着的理念与被直观的理念
局部 -
边界 -
对读 201 207 1639
复查 1671
论题 §244 首句中，直观这一活动、直观者和被直观者的指称能否互换？旧 S244 合并了前两项。华莱士初版与修订版的措辞又牵出后两项。这里检验两处改写各要添什么。
解释 先固定一个范围的理念。把名词性的“是直观”记为 P，在此范围反复使用某个指定的“直观者”条件 A。再假设用一个二元关系试读直观，分别看某点向外、向内是否有合要求的关联点。只许问不能区别某些对象的条件，记为对等价关系 E 封闭的测试。
结论 让一切满足 A 者的后续断定可用于范围内 P 者，恰好要求范围内 P 蕴涵 A。主动和被动在所有允许测试下相同，恰好要求出边和入边能双向逐一找到 E 等价的另一端。准许精确指名时归结为反向边存在。
见证 单点上 P 真、A 假可使旧式推理的两种中项分家。增至两点，后一前提可有真实例而仍失效。两点上单向边已能把主动、被动分开。在三点单向环上，每点都看且都被看。完全不分邻点的测试不能辨别方向，指名测试可以。
译读 anschauende 按主动分词读。把它解释成有某种出边的点，只为测量两篇英译引出的差异。原文没有写明二元关系和一套对端测试。
留白 没有证明直观必须分成两个对象，也未把外在反思、自由决断或自然的实存化约为入边和出边。此处的精确条件约束允许的换词推论，不能反过来判定作者的概念。
-/
namespace LL3M84

variables {X : Type}

-- 若后继断定限为一个已定的 N，可能碰巧为真。对所有 N 都保真才能反取 A 为必要条件。
theorem middle (D P A : X → Prop) :
    (∀ N : X → Prop, (∀ x, A x → N x) → ∀ x, D x → P x → N x) ↔
    ∀ x, D x → P x → A x :=
⟨λ h, h A (λ _ a,a), λ h N k x d p, k x (h x d p)⟩

-- 保持考察范围非空且 P 成立，若换掉中项，结论可失败。
theorem two_terms :
    ∃ D P A N : unit → Prop,
    (∀ x, D x → P x) ∧ (∀ x, A x → N x) ∧ (∃ x, D x ∧ ¬ N x) :=
⟨λ _, true, λ _, true, λ _, false, λ _, false, λ _ h,h, λ _ h,h, (),trivial, λ h,h⟩

def stable (E : X → X → Prop) (Q : X → Prop) :=
  ∀ x y, E x y → Q x → Q y
def out (R : X → X → Prop) (x : X) (Q : X → Prop) :=
  ∃ y, R x y ∧ Q y
def into (R : X → X → Prop) (x : X) (Q : X → Prop) :=
  ∃ y, R y x ∧ Q y
def same (E R : X → X → Prop) (x : X) :=
  ∀ Q, stable E Q → (out R x Q ↔ into R x Q)
def match_ends (E R : X → X → Prop) (x : X) :=
  (∀ y, R x y → ∃ z, R z x ∧ E y z) ∧
  (∀ y, R y x → ∃ z, R x z ∧ E y z)

-- 对端的每一等价类本身可用作测试。整个证明只用自反和传递两条要求。
theorem criterion (E R : X → X → Prop) (x : X)
    (e : ∀ y, E y y) (t : ∀ a b c, E a b → E b c → E a c) :
    same E R x ↔ match_ends E R x :=
begin
  have cls : ∀ y, stable E (E y) := λ y a b h k,t _ _ _ k h,
  split,
  { intro f, exact ⟨λ y a,(f _ (cls y)).mp ⟨y,a,e y⟩,
                    λ y a,(f _ (cls y)).mpr ⟨y,a,e y⟩⟩ },
  { intros h Q s, split,
    { intro a, cases a with y a, cases h.1 y a.1 with z b,
      exact ⟨z,b.1,s y z b.2 a.2⟩ },
    { intro a, cases a with y a, cases h.2 y a.1 with z b,
      exact ⟨z,b.1,s y z b.2 a.2⟩ } }
end

-- 对端都能精确指名时，指定位置的每一关系必须可反向。
theorem exact_names (R : X → X → Prop) (x : X) :
    same eq R x ↔ ∀ y, (R x y ↔ R y x) :=
begin
  apply iff.trans (criterion eq R x (λ _,rfl) (λ a b c h k,h.trans k)),
  split,
  { intros t y, split,
    { intro a, cases t.1 y a with z b, exact b.2.symm ▸ b.1 },
    { intro a, cases t.2 y a with z b, exact b.2.symm ▸ b.1 } },
  { intro h, exact ⟨λ y a,⟨y,(h y).mp a,rfl⟩,λ y a,⟨y,(h y).mpr a,rfl⟩⟩ }
end

-- 可保持直观者存在和后一前提有真实例。将直观的活动放在另一个位置仍会失去结论。
theorem populated :
    ∃ D P A N : bool → Prop,
    (∀ x, D x → P x) ∧ (∀ x, A x → N x) ∧ (∃ x, A x ∧ D x) ∧ (∃ x, D x ∧ ¬ N x) :=
begin
  refine ⟨λ _,true,λ _,true,λ x,x = tt,λ x,x = tt,λ _ h,h,λ _ h,h,
          ⟨tt,rfl,trivial⟩,ff,trivial,_⟩,
  intro e, cases e
end

-- 若不限制对端，两点的一条有向边也足以分开两种角色。
theorem two_points :
    ∃ R : bool → bool → Prop, out R ff (λ _, true) ∧ ¬ into R ff (λ _,true) :=
begin
  refine ⟨λ x y, x = ff ∧ y = tt,⟨tt,⟨rfl,rfl⟩,trivial⟩,_⟩,
  intro h, cases h with y p, cases p.1.2
end

inductive mark
| a | b | c
open mark
def next : mark → mark
| a := b
| b := c
| c := a
def ring (x y : mark) := next x = y

-- 每点都被看、都在看，仍不能保证在能指名的条件下角色相同。
theorem ring_test :
    (∀ x, same (λ _ _, true) ring x) ∧ ¬ same eq ring a :=
begin
  split,
  { intro x, apply (criterion _ _ x (λ _,trivial) (λ _ _ _ _ _,trivial)).mpr,
    have back : ring (next (next x)) x := by cases x; exact rfl,
    exact ⟨λ y h,⟨_,back,trivial⟩,λ y h,⟨next x,rfl,trivial⟩⟩ },
  { intro h, have k := ((exact_names _ a).mp h b).mp rfl, cases k }
end
end LL3M84

/-
LL3-M85 | 全部在此与唯独在此
局部 -
边界 1153
对读 1143 1147 1149 1151
复查 -
论题 §159 的一处异文改变限制的落点。沿第三版 alle 读作实体性的全部都在这种过渡与同一中得到说明，沿第二版 allein 的一种读法再要求别无他途。哪种条件容许互换？
解释 固定被考察的现实者。I 是用来检验实体性有无遗漏的方面，J 是可能提出的说明，R i j 表示 j 足以说明 i。K j 表示 j 经过文中所说的过渡及同一。覆盖要求每一方面都能据此说明，排他还要求任何可用说明均符合 K。检验的是这种解释方案的强度。
结论 排他加上各方面有说明就给出覆盖。若每种可用说明至少被一个方面单独需要，则覆盖也给出排他。各方面均有说明、两边都可列全且能判别关系和说明同异时，上述单独需要条件对任意 K 间的替换也属必要。
见证 一方面容许甲乙，另一方面只容许甲。仅接受甲即能覆盖，却不排除也能说明第一方面的乙。再增加一个只容许乙的方面，第一方面仍有两种说明，任一覆盖却已必须接受甲乙。
译读 1830 年第 159 页与 1840、1845 年本作 alle ihre Substantialität，1827 年第 152 页与电子稿作 allein。将后者的焦点放在“惟在过渡和同一中”是所比较的一个读法，未排除其他辖域。
留白 方面、说明和对任意 K 的量化均为检验而引入。若实体性只宜整体地谈，或候选说明只能按固定方式分组，就须缩小此模型的适用范围。它不证明自由从必然性的过渡，不能决定版本异文的作者意图。
-/
namespace LL3M85

variables {I J : Type} (R : I → J → Prop)

def available := ∀ i, ∃ j, R i j
def covers (K : J → Prop) := ∀ i, ∃ j, R i j ∧ K j
def sole (K : J → Prop) := ∀ i j, R i j → K j
def forces (i : I) (j : J) := ∀ k, R i k → k = j
def essential := ∀ i j, R i j → ∃ t, R t j ∧ forces R t j
def exchange := ∀ K, covers R K → sole R K

-- “只用这些”若没有可用性，容许根本没有说明。
theorem needs_existence (K : J → Prop) (h : sole R K) :
    covers R K ↔ available R :=
begin
  split,
  { intros a i, cases a i with j u, exact ⟨j,u.1⟩ },
  { intros a i, cases a i with j u, exact ⟨j,u,h i j u⟩ }
end

-- 每一种用得上的说明都至少在某一方面必不可少时，任何覆盖都必须包括它。
theorem needed_sufficient (e : essential R) : exchange R :=
begin
  intros K c i j a, cases e i j a with t h,
  cases c t with k u, exact (h.2 k u.1) ▸ u.2
end

-- 一旦每方面都能绕开某种可用说明，拿“不是它”作筛选即可驳回随意替换。
theorem bypass (i : I) (j : J) (a : R i j)
  (b : ∀ t, ∃ k, R t k ∧ k ≠ j) : ¬ exchange R :=
λ e, e (λ k, k ≠ j) b i j a rfl

-- 有限表上的构造性二分。每格必须给出判断，空表也包括在内。
theorem inspect {X : Type} (P Q : X → Prop) (d : ∀ x, P x ∨ Q x)
  (xs : list X) : (∃ x, x ∈ xs ∧ P x) ∨ (∀ x, x ∈ xs → Q x) :=
begin
  induction xs with y ys ih,
  { exact or.inr (λ x m, false.elim (list.not_mem_nil x m)) },
  cases d y with p q,
  { exact or.inl ⟨y,list.mem_cons_self _ _,p⟩ },
  cases ih with p a,
  { cases p with z h, exact or.inl ⟨z,list.mem_cons_of_mem _ h.1,h.2⟩ },
  right, intros x m, cases (list.mem_cons_iff _ _ _).mp m with e t,
  { cases e, exact q },
  exact a x t
end

-- 在固定方面，搜索一个替代说明。若没有，就得到排除所有别项的证明。
theorem one_row (js : list J) (allj : ∀ j, j ∈ js)
  (d : ∀ i j, R i j ∨ ¬ R i j) (eq : ∀ j k : J, j = k ∨ j ≠ k)
  (j : J) (i : I) : forces R i j ∨ ∃ k, R i k ∧ k ≠ j :=
begin
  have test : ∀ k, (R i k ∧ k ≠ j) ∨ (R i k → k = j),
  { intro k, cases d i k with h h,
    { cases eq k j with e n, exact or.inr (λ _, e), exact or.inl ⟨h,n⟩ },
    exact or.inr (λ a, false.elim (h a)) },
  cases inspect _ _ test js with a n,
  { cases a with k h, exact or.inr ⟨k,h.2⟩ },
  exact or.inl (λ k, n k (allj k))
end

-- 若两张表均可列全并判定，任意换读的充要条件正是每种可用说明都被某个方面单独需要。
theorem finite_criterion (avail : available R) (is : list I) (js : list J)
  (alli : ∀ i, i ∈ is) (allj : ∀ j, j ∈ js)
  (d : ∀ i j, R i j ∨ ¬ R i j) (eq : ∀ j k : J, j = k ∨ j ≠ k) :
    exchange R ↔ essential R :=
begin
  refine ⟨_,needed_sufficient R⟩,
  intros e i j a, cases inspect _ _ (one_row R js allj d eq j) is with u h,
  { cases u with t z, cases avail t with k q,
    exact ⟨t,(z.2 k q) ▸ q,z.2⟩ },
  exact false.elim (bypass R i j a (λ t, h t (alli t)) e)
end

def two (i j : bool) := i = ff ∨ j = ff
def chosen (j : bool) := j = ff

-- 同一方面可以有替代说明。只接受甲已能覆盖两方面，乙却也是可用说明。
theorem two_rows : covers two chosen ∧ ¬ sole two chosen :=
begin
  split,
  { exact λ i, ⟨ff, or.inr rfl,rfl⟩ },
  intro h, have u : tt = ff := h ff tt (or.inl rfl), cases u
end

def three (i : option bool) (j : bool) := i = none ∨ some j = i

-- 增加单独要求乙的方面后，仍有一行容纳两种说明，任意覆盖已经排他。
theorem three_rows : exchange three ∧ three none ff ∧ three none tt ∧
    available three :=
begin
  refine ⟨needed_sufficient three _,or.inl rfl,or.inl rfl,_⟩,
  { intros i j h, refine ⟨some j,or.inr rfl,_⟩, intros k q,
    cases q with bad good, cases bad, injection good },
  { intro i, cases i with b, exact ⟨ff,or.inl rfl⟩, exact ⟨b,or.inr rfl⟩ }
end

-- 若拒绝预设每方面都有说明，一项空缺就能使形式上的任意替换为真。
theorem missing : exchange (λ i j : bool, i = tt) ∧
    ¬ essential (λ i j : bool, i = tt) :=
begin
  split,
  { intros K c, cases c ff with j a, cases a.1 },
  intro e, cases e tt ff rfl with t h,
  have bad : tt = ff := h.2 tt h.1, cases bad
end

end LL3M85

/-
LL3-M86 | 受条件限制，是否就没有任何余地
局部 -
边界 57
对读 39 59 1153
复查 -
论题 第二版序的长注质疑一个两难。先截取其中关于行动的推理。如果凡可做的事均受条件制约，单凭这一点能推出在既定条件下决不可能有两项可做的事吗？
解释 R g a 是给定 g 时行动 a 可行。受制约暂按反事实限制来检验，每个实际可行项在某种条件下不可行。完全独立的候选义是有一项在一切条件下都可行。有余地指在同一条件下有两种不同的可行行动。拿余地试探行动被唯一规定的读法，未以它定义自由。
结论 每项受制约且有选择时，两角均落空。给定至少一个条件且每项受制约，两难成立恰须同一条件下的任一可行项都排斥别项。若可判别行动同异，这也就相当于同行至多一项。处处有两项可选又无不受制约者，至少要有三个不同的行动。条件只有两种时至少要四个。
见证 三种条件与三项行动，同号时禁行，其余均许。每项都受制约，每处仍可选。若条件只有两种，各带自己的两项行动，共四项也能做到。所给数目是带明示见证的界限。
译读 bedingt 与 bewirkt 分作受条件限制与被造成。黑格尔转述的第一角还涉及存在和自由的假象，第二角还涉及绝对的本原及神的数目。限制与唯一规定之间的距离只是其中可以单独核查的一步。
留白 更强的“决定一切”之义可以直接排除选项。自由也未必要求备选行动。本模型不解决本原、意志最终根据或神学真伪，未把托卢克所述知性两难当作他的全部立场。参 LL3-TP2。
-/
namespace LL3M86
variables {G A : Type} (R : G → A → Prop)

def limited := ∀ g a, R g a → ∃ h, ¬ R h a
def independent := ∃ a, ∀ g, R g a
def room (g : G) := ∃ a b, R g a ∧ R g b ∧ a ≠ b
def dilemma := (limited R ∧ ¬ ∃ g, room R g) ∨ independent R
def exclusion := ∀ g a b, R g a → a ≠ b → ¬ R g b

-- 有一个实在条件时，所有可行项均受制约排除处处可行的一项。
theorem excluded (g : G) (lim : limited R) : ¬ independent R :=
begin
  intro p, cases p with a h, cases lim g a (h g) with k no, exact no (h k)
end

-- 已有制约时，两难穷尽其余可能恰好需要同行互斥。这里不需要可判性。
theorem hinges (x : G) (lim : limited R) : dilemma R ↔ exclusion R :=
begin
  split,
  { intros d g a b u ne v, cases d with h i,
    exact h.2 ⟨g,a,b,u,v,ne⟩, exact excluded R x lim i },
  { intro h, refine or.inl ⟨lim,_⟩, intro r,
    cases r with g c, cases c with a c, cases c with b w,
    exact h g a b w.1 w.2.2 w.2.1 }
end

-- 若行动同异可辨，排除选项也就给出同一条件下的至多唯一性。
theorem functionality (d : ∀ a b : A, a = b ∨ a ≠ b) :
    exclusion R ↔ ∀ g a b, R g a → R g b → a = b :=
begin
  split,
  { intros h g a b u v, cases d a b with e n, exact e, exact false.elim (h g a b u n v) },
  exact λ h g a b u n v, n (h g a b u v)
end

-- 同时给出有选择的地点和每一选项的限制，便可直接排除两角。
theorem neither (lim : limited R) (x : G) (r : room R x) : ¬ dilemma R :=
begin
  intro h, cases h with h h, exact h.2 ⟨x,r⟩, exact excluded R x lim h
end

-- 至少有一个条件，且处处有选择。要使每项受限制，必须能指出三个不同的行动。
theorem three_needed (x : G) (r : ∀ g, room R g) (lim : limited R) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
begin
  cases r x with a p, cases p with b u,
  cases lim x a u.1 with h no, cases r h with c q, cases q with e v,
  exact ⟨a,c,e,λ z, no (z.symm ▸ v.1),λ z, no (z.symm ▸ v.2.1),v.2.2⟩
end

-- 条件只有两个时，两行不能共用任何一项。
theorem disjoint (S : bool → A → Prop) (lim : limited S) :
    ∀ a b, S ff a → S tt b → a ≠ b :=
begin
  intros a b u v e, cases e,
  cases lim ff a u with g h, cases g, exact h u, exact h v
end

-- 因此在两个条件的情形可以实际取出四个两两不同的行动。
theorem four_needed (S : bool → A → Prop) (lim : limited S) (r : ∀ g, room S g) :
    ∃ a b c d : A, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
begin
  cases r ff with a p, cases p with b u,
  cases r tt with c q, cases q with d v,
  have h := disjoint S lim,
  exact ⟨a,b,c,d,u.2.2,h _ _ u.1 v.1,h _ _ u.1 v.2.1,
    h _ _ u.2.1 v.1,h _ _ u.2.1 v.2.1,v.2.2⟩
end

inductive point | a | b | c
open point
def cycle (g i : point) := g ≠ i
def fork (g : bool) (i : bool × bool) := g = i.1

-- 三行三列，只禁对角线。每一列有禁处，每一行有两个位置，两难不穷尽。
theorem three_suffice : limited cycle ∧ (∀ g, room cycle g) ∧ ¬ dilemma cycle :=
begin
  have h : limited cycle := λ g i _, ⟨i,λ f, f rfl⟩,
  have k : ∀ g, room cycle g,
  { intro g, cases g,
    { exact ⟨b,c,λ e, by cases e,λ e, by cases e,λ e, by cases e⟩ },
    { exact ⟨a,c,λ e, by cases e,λ e, by cases e,λ e, by cases e⟩ },
    { exact ⟨a,b,λ e, by cases e,λ e, by cases e,λ e, by cases e⟩ } },
  exact ⟨h,k,neither cycle h a (k a)⟩
end

-- 两行四列。行动第一个记号表示它所要求的条件，第二个记号仍然可选。
theorem four_suffice : limited fork ∧ (∀ g, room fork g) ∧ ¬ dilemma fork :=
begin
  have h : limited fork,
  { intros g i u, cases i with x y, cases x,
    exact ⟨tt,λ e, by cases e⟩, exact ⟨ff,λ e, by cases e⟩ },
  have k : ∀ g, room fork g,
  { intro g, refine ⟨(g,ff),(g,tt),rfl,rfl,_⟩, intro e,
    have bad : ff = tt := congr_arg prod.snd e, cases bad },
  exact ⟨h,k,neither fork h ff (k ff)⟩
end

end LL3M86

/-
LL3-M87 | 神的数目与每一个都被算作神
局部 59
边界 -
对读 39 57 431 691
复查 -
论题 二序注从本原加上有自己存在和行动的各物的数目，转到“全部”。若按当事各物逐一计入，什么使这个转折有效？若只承诺数目相当，还需要什么？
解释 X 暂取一个含本原在内的共同范围。以 o 指本原，B、A 分别表示有自己的存在和行动。直接读法把本原和同时有这两项的别物都放进 G。计数读法只要求从所计者向 G 有不同的对应项。它甚至弱于数目精确相等。
结论 在本原可认出的条件下，直接读法对任意 G 都能推出每物皆在 G 中，恰须本原以外各物皆有两项。若所计者确为全域、全域可列全且可判等，计数读法也已足够。无此有限性，保留本原且与所列部分一一相配，仍可能漏掉某物。
见证 两个对象均有自身存在，另一个却无自己的行动，因而直接计法可以只列本原。无限例以 0 为本原，固定 0，所有正数后移一格。它与去掉 1 的范围一一对应，1 仍是域内一物。
译读 eine große Anzahl 与 Alles 分别译许多和全部。读 eignes Sein und Handeln 时保留后半项。所谓诸神在这里取决于转述中的分类，不用神学上的实际存在作模型假设。
留白 原文的反诘或意在把逐个认定已隐含在对方前提中，未必在推算基数。有限一词在原文也不表示论域可列全。模型不从多个神推出万物同一，更未决定何种学说应称作泛神论。参 LL3-TP2。
-/
namespace LL3M87

variables {X : Type}

def counted (o : X) (B A : X → Prop) (x : X) :=
  x = o ∨ (x ≠ o ∧ B x ∧ A x)

-- 对“算作神”的任何延伸都能推出全称，必须且只须其余各物都有这两项。
theorem pointwise (o : X) (B A : X → Prop) (d : ∀ x, x = o ∨ x ≠ o) :
    (∀ G : X → Prop, (∀ x, counted o B A x → G x) → ∀ x, G x) ↔
    (∀ x, x ≠ o → B x ∧ A x) :=
begin
  split,
  { intros h x ne, cases h (counted o B A) (λ y a, a) x with e q,
    exact false.elim (ne e), exact q.2 },
  { intros h G c x, apply c, cases d x with e n,
    exact or.inl e, exact or.inr ⟨n,h x n⟩ }
end

-- 所有对象均有自己的存在，仍可有非本原者不具自己的行动。
theorem existence_alone :
  ∃ B A G : bool → Prop, (∀ x, B x) ∧
    (∀ x, counted ff B A x → G x) ∧ G ff ∧ ¬ G tt :=
begin
  refine ⟨λ _, true,λ x, x = ff,λ x, x = ff,λ _, trivial,_,rfl,λ e, by cases e⟩,
  intros x h, cases h with e k, exact e, exact k.2.2
end

def exchange [decidable_eq X] (a b x : X) :=
  if x = a then b else if x = b then a else x

-- 交换两个位置，可由同一交换复原，也允许两位置重合。
theorem twice [decidable_eq X] (a b x : X) :
  exchange a b (exchange a b x) = x :=
begin
  have left : exchange a b a = b := if_pos rfl,
  have right : exchange a b b = a,
  { unfold exchange, cases decidable.em (b = a) with e n,
    exact (if_pos e).trans e, exact (if_neg n).trans (if_pos rfl) },
  cases decidable.em (x = a) with e n,
  { cases e, rw [left,right] },
  cases decidable.em (x = b) with e m,
  { cases e, rw [right,left] },
  have fixed : exchange a b x = x := (if_neg n).trans (if_neg m),
  rw [fixed,fixed]
end

-- 若表外已经逐一固定，单射便不会漏项。把表头和它的像对调后，只需处理较短的表。
theorem finite_support [decidable_eq X] (xs : list X) :
  ∀ f : X → X, function.injective f → (∀ z, z ∉ xs → f z = z) → function.surjective f :=
begin
  induction xs with a xs ih,
  { intros f u h z, exact ⟨z,h z (list.not_mem_nil z)⟩ },
  intros f u h y,
  let s := exchange a (f a),
  let g := λ x, s (f x),
  have inv : ∀ t, s (s t) = t := twice a (f a),
  have inj : function.injective g,
  { intros z w e, apply u, exact (inv (f z)).symm.trans ((congr_arg s e).trans (inv (f w))) },
  have rest : ∀ z, z ∉ xs → g z = z,
  { intros z nz, cases decidable.em (z = a) with e n,
    { have left : s a = f a := if_pos rfl,
      exact (congr_arg g e).trans (((congr_arg s left.symm).trans (inv a)).trans e.symm) },
    have fixed : f z = z := h z (λ m, or.elim ((list.mem_cons_iff _ _ _).mp m) n nz),
    have nf : z ≠ f a := λ e, n (u (fixed.trans e)),
    have sw : s z = z := (if_neg n).trans (if_neg nf),
    exact (congr_arg s fixed).trans sw },
  cases ih g inj rest (s y) with z hz,
  exact ⟨z,(inv (f z)).symm.trans ((congr_arg s hz).trans (inv y))⟩
end

-- 若每物都有一个各不相同的域内对应项，且所有对应项都计入，有限全表内已无遗漏。
theorem finite_count [decidable_eq X] (xs : list X) (allx : ∀ x, x ∈ xs)
    (G : X → Prop) (f : X → X) (u : function.injective f) (h : ∀ x, G (f x)) :
    ∀ y, G y :=
begin
  intro y,
  cases finite_support xs f u (λ z n, false.elim (n (allx z))) y with x e,
  exact e ▸ h x
end

def move : ℕ → ℕ
| 0 := 0
| (nat.succ n) := nat.succ (nat.succ n)

-- 无限范围里固定本原 0，仍可与恰好漏掉 1 的范围一一相配。
theorem missing_one : move 0 = 0 ∧ function.injective move ∧
  (∀ y, (∃ x, move x = y) ↔ y ≠ 1) ∧ ¬ (∀ y : ℕ, y ≠ 1) :=
begin
  refine ⟨rfl,_,_,λ h, h 1 rfl⟩,
  { intros x y h, cases x with x, cases y with y, refl, cases h,
    cases y with y, cases h, exact congr_arg nat.succ (nat.succ.inj (nat.succ.inj h)) },
  { intro y, split,
    { intros p e, cases p with x h, have eqn : move x = 1 := h.trans e,
      cases x, cases eqn, cases eqn },
    { intro ne, cases y with y, exact ⟨0,rfl⟩, cases y with y,
      exact false.elim (ne rfl), exact ⟨nat.succ y,rfl⟩ } }
end
end LL3M87

/-
LL3-M88 | 确实说过的半句，何以成为不实的转述
局部 -
边界 -
对读 39 41 63 605
复查 37
论题 第二版序“天和地”一例。旧 E001 从两项同真出发排除“未造地”。这里另问只把造天记下来时，何时能把摘录中没有肯定某项读成说话人否认这一项？
解释 Q 是可以追问的事项，S 的正负栏分别记录原话明确肯定和明确否认，允许两栏皆空。R 为摘录。真实摘录要求所录两栏逐项可靠，不要求抄全。K 只选本次要回答的问题。问的是对言说的归属，不断定所言事情发生。
结论 在原话一致、摘录肯定栏可靠且可查的条件下，能从摘录未肯定推出原话明确否定，恰须在所问范围内不漏肯定并且原话逐项表态。只要推断方向成立，删掉相关的肯定就已会导致矛盾。若要求同时正确恢复正负两栏，还须保全相关的否定。
见证 造天造地都明说，只录天，摘录本身真实，推成否认造地则不实。全抄一份只说造天的原话，也不能把没有谈地说成否认。即使另给否认造地，仍能让关于物质永恒的一项留空。
译读 das Faktum ist richtig 依所取的话段说，vollkommen falsch 则依他人怎样理解该事实说。记载事实、归属结论、断言内容是否为真须分层。
留白 本模型暂把合说的对象逐一登记。引句是否报告信念、是否有省略标记、未提所生的语用暗示都未约化为否定。黑格尔以例类比哲学上的割裂，尚须逐处说明失去的环节怎样改变了原意。
-/
namespace LL3M88

structure report (Q : Type) :=
(yes : Q → Prop)
(no : Q → Prop)

variables {Q : Type} (S R : report Q) (K : Q → Prop)
def consistent := ∀ q, S.yes q → ¬ S.no q
def honest := (∀ q, R.yes q → S.yes q) ∧ (∀ q, R.no q → S.no q)
def complete := ∀ q, K q → S.yes q ∨ S.no q
def saved (P P' : Q → Prop) := ∀ q, K q → P q → P' q
def silence := ∀ q, K q → ¬ R.yes q → S.no q

-- 若原话表态且肯定无遗漏，便可以从未录肯定推出原话否定。
theorem safe (c : complete S K) (k : saved K S.yes R.yes) : silence S R K :=
begin
  intros q h n, cases c q h with a b, exact false.elim (n (k q h a)), exact b
end

-- 只给出一致性，已能反证原话中的肯定不可能明确地在摘录中缺席。
theorem cannot_omit (h : silence S R K) (c : consistent S) :
    ∀ q, K q → S.yes q → ¬ ¬ R.yes q :=
λ q k a n, c q a (h q k n)

-- 若正栏可查且无伪录，空白能作否定，恰好要求原本逐项表态并且不漏其肯定。
theorem criterion (c : consistent S) (a : ∀ q, R.yes q → S.yes q)
   (d : ∀ q, R.yes q ∨ ¬ R.yes q) :
   silence S R K ↔ complete S K ∧ saved K S.yes R.yes :=
begin
  refine ⟨_,λ h, safe S R K h.1 h.2⟩, intro h, split,
  { intros q k, cases d q with u n, exact or.inl (a q u), exact or.inr (h q k n) },
  { intros q k y, cases d q with u n, exact u,
    exact false.elim (cannot_omit S R K h c q k y n) }
end

-- 若把整份摘录作为原话在这些事项上的完整记录，则负栏也得无遗漏。可不要求逐题表态。
theorem record (a : honest S R) :
    (∀ q, K q → (S.yes q ↔ R.yes q) ∧ (S.no q ↔ R.no q)) ↔
    saved K S.yes R.yes ∧ saved K S.no R.no :=
begin
  split,
  { intro h, exact ⟨λ q k, (h q k).1.mp,λ q k, (h q k).2.mp⟩ },
  { intro h, exact λ q k, ⟨⟨h.1 q k,a.1 q⟩,⟨h.2 q k,a.2 q⟩⟩ }
end

inductive issue | sky | earth | eternal
open issue
def asked (q : issue) := q = sky ∨ q = earth
def together : report issue := ⟨asked,λ _, false⟩
def excerpt : report issue := ⟨λ q, q = sky,λ _, false⟩
def denial : report issue := ⟨λ q, q = sky,λ q, q = earth⟩

-- 两项原话都肯定，半句并无伪录，但仅靠摘录的空白不能把第二项说成原话已否认。
theorem heaven : honest together excerpt ∧ consistent together ∧ complete together asked ∧
    excerpt.yes sky ∧ together.yes earth ∧ ¬ excerpt.yes earth ∧ ¬ silence together excerpt asked :=
begin
  have n : ¬ excerpt.yes earth := λ e, by cases e,
  exact ⟨⟨λ q h,or.inl h,λ q h,h⟩,λ q _ h,h,λ q h,or.inl h,rfl,or.inr rfl,n,λ f,f earth (or.inr rfl) n⟩
end

-- 原话只说天，即使原封全录，对地的沉默仍然有别于否认。
theorem abstention : honest excerpt excerpt ∧ saved asked excerpt.yes excerpt.yes ∧
    ¬ complete excerpt asked ∧ ¬ silence excerpt excerpt asked :=
begin
  have n : ¬ excerpt.yes earth := λ e, by cases e,
  exact ⟨⟨λ q u,u,λ q u,u⟩,λ q h a,a,λ c,or.elim (c earth (or.inr rfl)) n (λ f,f),
      λ f,f earth (or.inr rfl) n⟩
end

-- 同一摘录也能来自明确否认地被造的原话。此时空白推断对所问两项都对，却没有录全负栏。
theorem negative_loss : honest denial excerpt ∧ consistent denial ∧
    silence denial excerpt asked ∧ ¬ saved asked denial.no excerpt.no :=
begin
  refine ⟨⟨λ q u,u,λ q u,false.elim u⟩,_,_,λ h,h earth (or.inr rfl) rfl⟩,
  { intros q u n, change q = sky at u, cases u, cases n },
  { intros q h n, cases h with e e, exact false.elim (n e), exact e }
end

-- 即使给定原话否认造地，也不能无另加前提就把物质永恒归给说话人。
theorem extra : denial.no earth ∧ ¬ denial.yes eternal ∧ ¬ denial.no eternal :=
⟨rfl,λ e, by cases e,λ e, by cases e⟩
end LL3M88

/-
LL3-M89 | 已信、尚未领受和将来领受
局部 73
边界 -
对读 75 79
复查 -
论题 第三版序按门徒已有确信而尚待领受精神来分开条件与完成。哪一步能否定“已信就已领受”？何时可以从将来领受推到已经领受？
解释 x 表示一个人及所处的经历，t 表示时刻。F x t 表示信，G x t 表示已领受。把 sollen 暂时加强成以后确有一个时刻已领受。先在任意先后关系上论证，再以自然数时点比较各人的将来和全体的共同日期。
结论 已信而尚未领受本身就推翻当下充分性，不依赖以后会不会领受。仅凭后来确有领受就要对任意 F 推出当下充分，恰须 G 能沿先后次序倒推。若已领受的记录不失，逐人有将来等价于每份有限名单都有共同的将来时点。全体的同一时点仍须附加条件。
见证 编号 n 的人自始就信，自 n 加一时起已领受。每份有限名单都有共同的将来时点，却没有全体的共同日期。反向看，各人事前已有信也不保证每个信者都将领受。
译读 只在所读句的经历中对比 noch nicht 和 erst später。把 bedingende Grundlage 写成先行条件，是为了同充分性分开。义务、应许与事实预告不可任意互换。
留白 自然数模型和共同日期是检验过强读法的附加试验。未把精神等同于钟表事件，未从经文本身推出黑格尔的真理观。参 LL3-TP3。
-/
namespace LL3M89

variables {X T : Type} (lt : T → T → Prop) (F G : X → T → Prop)

def later := ∀ x t, F x t → ∃ u, lt t u ∧ G x u
def earlier := ∀ x u, G x u → ∃ t, lt t u ∧ F x t
def now := ∀ x t, F x t → G x t
def retrospect := ∀ x t u, lt t u → G x u → G x t

-- “到时才领受”的一个具体先例已经够用。此处不需先许诺将来。
theorem not_yet (x : X) (t : T) (f : F x t) (g : ¬ G x t) : ¬ now F G :=
λ h, g (h x t f)

-- 要使任意信者群都能从后来推回当下，恰需“已领受”在时间上能往回传。
theorem back : (∀ f : X → T → Prop, later lt f G → now f G) ↔ retrospect lt G :=
begin
  split,
  { intros h x t u r g,
    exact h (λ y s, ∃ v, lt s v ∧ G y v) (λ y s z,z) x t ⟨u,r,g⟩ },
  { intros h f p x t b,
    cases p x t b with u v, exact h x t u v.1 v.2 }
end

-- 两人都在初时以后领受，只有一人信。从信推到后来领受，仍不要求所有领受者先信。
theorem later_not_earlier :
    later (λ i j : ℕ, i < j) (λ b : bool, λ t, b = tt) (λ b : bool, λ t, 0 < t) ∧
    ¬ earlier (λ i j : ℕ, i < j) (λ b : bool, λ t, b = tt) (λ b : bool, λ t, 0 < t) :=
begin
  refine ⟨λ b t h,⟨t.succ,nat.lt_succ_self _,nat.succ_pos _⟩,_⟩,
  intro e, cases e ff 1 (nat.succ_pos 0) with t p, cases p.2
end

-- 有领受者且所有领受均以曾信为条件，另一名信者仍可能一直没有领受。
theorem earlier_not_later :
    earlier (λ i j : ℕ, i < j) (λ b : bool, λ t, true) (λ b : bool, λ t, b = tt ∧ 0 < t) ∧
    (∃ b : bool, ∃ t : ℕ, b = tt ∧ 0 < t) ∧
    ¬ later (λ i j : ℕ, i < j) (λ b : bool, λ t, true) (λ b : bool, λ t, b = tt ∧ 0 < t) :=
begin
  refine ⟨λ b t p, ⟨0,p.2,trivial⟩,⟨tt,1,rfl,nat.succ_pos 0⟩,_⟩,
  intro l, cases l ff 0 trivial with u p, cases p.2.1
end

section times
variables (P : X → ℕ → Prop)
def retained := ∀ x u v, u ≤ v → P x u → P x v
def every_list (t : ℕ) := ∀ xs : list X, ∃ u, t < u ∧ ∀ x ∈ xs, P x u

-- 时间不必相同也不妨碍有限名单的合并，条件是已经领受的记录到后来仍在。
theorem finite_dates (keep : retained P) (t : ℕ) :
    (∀ x, ∃ u, t < u ∧ P x u) ↔ every_list P t :=
begin
  split,
  { intros h xs,
    induction xs with y ys ih,
    { refine ⟨t.succ,nat.lt_succ_self _,_⟩, intros x m, exact false.elim (list.not_mem_nil x m) },
    { cases h y with a p, cases ih with b q,
      refine ⟨a+b,nat.lt_of_lt_of_le p.1 (nat.le_add_right a b),_⟩,
      intros x m, cases (list.mem_cons_iff _ _ _).mp m with hy inys,
      { cases hy, exact keep _ _ _ (nat.le_add_right _ _) p.2 },
      { exact keep _ _ _ (nat.le_add_left _ _) (q.2 x inys) } } },
  { intros h x, cases h [x] with u z,
    exact ⟨u,z.1,z.2 x ((list.mem_cons_iff _ _ _).mpr (or.inl rfl))⟩ }
end

-- 若把名单给全了，才可直接把这份有限见证用到全体。
theorem exhaustive (keep : retained P) (t : ℕ) (xs : list X) (c : ∀ x, x ∈ xs)
    (h : ∀ x, ∃ u, t < u ∧ P x u) : ∃ u, t < u ∧ ∀ x, P x u :=
begin
  cases (finite_dates P keep t).mp h xs with u z, exact ⟨u,z.1,λ x,z.2 x (c x)⟩
end

-- 同一事件若只记发生的一瞬，甚至两个人的时刻都不必重合。
theorem fleeting :
    (∀ b : bool, ∃ u : ℕ, 0 < u ∧ u = cond b 1 2) ∧
    ¬ (∃ u : ℕ, ∀ b : bool, u = cond b 1 2) :=
begin
  split,
  { intro b, cases b, exact ⟨2,nat.succ_pos 1,rfl⟩, exact ⟨1,nat.succ_pos 0,rfl⟩ },
  { intro p, cases p with u q, have e : (1:ℕ) = 2 := (q tt).symm.trans (q ff), cases e }
end

def delayed (n t : ℕ) := n < t

-- 一个经历族同时具备两个方向、记录留存、当初尚未，以及无共同日期。
theorem staggered :
    later (λ i j : ℕ, i < j) (λ n : ℕ, λ t, true) delayed ∧
    earlier (λ i j : ℕ, i < j) (λ n : ℕ, λ t, true) delayed ∧
    (∀ n, ¬ delayed n 0) ∧ retained delayed ∧
    (∀ t, every_list delayed t) ∧ ¬ (∃ u, ∀ n, delayed n u) :=
begin
  have h : ∀ t n, ∃ u, t < u ∧ delayed n u :=
    λ t n,⟨(t+n).succ,nat.lt_succ_of_le (nat.le_add_right _ _),nat.lt_succ_of_le (nat.le_add_left _ _)⟩,
  have keep : retained delayed := λ n u v le p,nat.lt_of_lt_of_le p le,
  refine ⟨λ n t p,h t n,λ n u p,⟨0,nat.lt_of_le_of_lt (nat.zero_le _) p,trivial⟩,
     λ n,nat.not_lt_zero _,keep,λ t,(finite_dates delayed keep t).mp (h t),_⟩,
  intro all, cases all with u p, exact nat.lt_irrefl u (p u)
end

end times
end LL3M89

/-
LL3-M90 | 无人强迫，自己却不能不做
局部 79
边界 -
对读 75 81
复查 -
论题 第三版序把无人强迫从事哲学同某些主体内在的必然性放在一起。在何种意义下，两句可以同真？“这在他内心是必要的”是否足以使“按外在条件他也别无选择”成立？
解释 固定一位有此需要的人。E 是就外在处境仍可行的做法，I 是也合乎其内在需要的做法。暂用 E 中确有不做者来加强“没有外在强制”。A 是他从事哲学。先在给定 A 上检验，再比较何时这一推法对所有 A 成立。
结论 若 I 非空且包含于 E，内在必然与一个外在可行的不做例合起来，使 E 里有两种选择。由内在一律推到外在必然，任取 A 都可靠的条件是每种外在做法也都合于 I。只允许有限表达手段时，逐一能分和一起能分有别。
见证 两种做法按外在处境都可行，唯有做符合内在需要。另有三种做法，其中两种符合内在需要。两种可说的区别各能单独把一种内部做法与外部做法分开，却都不能同时代表两种内部做法。有限名单加上析取可消除此障碍。
译读 把 Nötigung 与 innere Notwendigkeit 分译“强迫”和“内在必然性”。不把 wo es vorhanden ist 的限制抹去。末段向别人提出要求另属一个行为。
留白 缺少外力强迫未必保证真有其他可行选择，内在需要也未必是行动决定律。此处给一种相容读法。表达范围与有限名单只检验更强的普遍推法，不预设黑格尔接受这套可能性语义。参 LL3-TP3。
-/
namespace LL3M90
variables {X : Type} (I E A : X → Prop)
def must := ∀ x, I x → A x
def alternative := ∃ x, E x ∧ ¬ A x
def open_both := (∃ x, E x ∧ A x) ∧ alternative E A

-- 对一项固定活动，两个命题可使外在选择真的有两面。需要排除内层空无一例。
theorem fixed (someI : ∃ x, I x) (within : ∀ x, I x → E x)
    (m : must I A) (o : alternative E A) :
    open_both E A ∧ (∃ y, E y ∧ ¬ I y) :=
begin
  cases someI with x hx, cases o with y hy,
  exact ⟨⟨⟨x,within x hx,m x hx⟩,⟨y,hy⟩⟩,⟨y,hy.1,λ iy,hy.2 (m y iy)⟩⟩
end

-- 若由内推外对全部活动都有效，就只能把外在可行者全算作内在也许可。
theorem transfer :
    (∀ P : X → Prop, must I P → must E P) ↔ ∀ x, E x → I x :=
⟨λ h, h I (λ x i,i),λ h P m x e,m x (h x e)⟩

-- 构造明确的外在反例，和单有“并非都可转移”的否定不同。
theorem positive_gap :
    (∃ P : X → Prop, must I P ∧ alternative E P) ↔ ∃ y, E y ∧ ¬ I y :=
begin
  split,
  { intro h, cases h with P s, cases s.2 with y p, exact ⟨y,p.1,λ v,p.2 (s.1 _ v)⟩ },
  { exact λ h,⟨I,λ x i,i,h⟩ }
end

-- 同一个人、同一活动，两种必然性有不同的根据。另一位未必有这样的内在需要。
theorem two_people :
    ∃ F : bool → bool → Prop, ∃ W P : bool → Prop,
      (∀ a, ∃ x, F a x) ∧ (∀ a x, F a x → W x) ∧
      must (F tt) P ∧ alternative W P ∧ ¬ must (F ff) P :=
begin
  refine ⟨λ a x,a = tt → x = tt,λ x,true,λ x,x = tt,λ a,⟨tt,λ _,rfl⟩,
    λ a x i,trivial,λ x h,h rfl,⟨ff,trivial,_⟩,_⟩,
  { intro p, cases p },
  { intro m, have r : ff = tt := m ff (λ h, h), cases r }
end

section limits
variables (C : (X → Prop) → Prop) (y : X)
def single := ∀ x, I x → ∃ P, C P ∧ P x ∧ ¬ P y
def shared := ∃ P, C P ∧ must I P ∧ ¬ P y

-- 如果可说的内容有限制，反例所需的同一项活动，至少能在每个内层做法处分别给出。
theorem necessary (p : shared I C y) : single I C y :=
begin
  cases p with P h, exact λ x i,⟨P,h.1,h.2.1 x i,h.2.2⟩
end

-- 能逐一分开，未必有一项兼顾全部。反例中两个内部做法可各用自己的名称。
theorem not_shared :
    ∃ F : bool × bool → Prop, ∃ D : ((bool × bool) → Prop) → Prop, ∃ z,
      single F D z ∧ ¬ shared F D z :=
begin
  refine ⟨λ x,x.1 = tt,λ P,∃ b : bool,∀ x,P x ↔ x = (tt,b),(ff,ff),_,_⟩,
  { intros x h, cases x with a b, change a = tt at h, cases h,
    refine ⟨λ x,x = (tt,b),⟨b,λ x,iff.rfl⟩,rfl,_⟩, intro e, cases e },
  { intro h, cases h with P p, cases p.1 with b s,
    have a : (tt,tt) = (tt,b) := (s _).mp (p.2.1 (tt,tt) rfl),
    have d : (tt,ff) = (tt,b) := (s _).mp (p.2.1 (tt,ff) rfl),
    have bad := a.trans d.symm, cases bad }
end

-- 有限名单可用析取合并，但需要一种起始的假项或另给非空的处理。
theorem by_list (empty : C (λ _,false))
    (join : ∀ P Q, C P → C Q → C (λ x,P x ∨ Q x))
    (one : single I C y) (xs : list X) (inside : ∀ x ∈ xs, I x) :
    ∃ P, C P ∧ (∀ x ∈ xs, P x) ∧ ¬ P y :=
begin
  induction xs with a l ih,
  { refine ⟨λ _,false,empty,_,λ h,h⟩, intros x m, exact list.not_mem_nil x m },
  { cases one a (inside a ((list.mem_cons_iff _ _ _).mpr (or.inl rfl))) with P p,
    cases ih (λ x m,inside x ((list.mem_cons_iff _ _ _).mpr (or.inr m))) with Q q,
    refine ⟨λ x,P x ∨ Q x,join P Q p.1 q.1,_,λ h,or.elim h p.2.2 q.2.2⟩,
    intros x m, cases (list.mem_cons_iff _ _ _).mp m with e s,
    { cases e, exact or.inl p.2.1 },
    { exact or.inr (q.2.1 x s) } }
end

-- 名单列全且允许相应的合成，才从逐个区别得到同时区别的这个充分条件。
theorem finite_union (empty : C (λ _,false))
    (join : ∀ P Q, C P → C Q → C (λ x,P x ∨ Q x))
    (xs : list X) (covers : ∀ x, I x ↔ x ∈ xs) :
    single I C y ↔ shared I C y :=
begin
  split,
  { intro h,
    cases by_list I C y empty join h xs (λ x,(covers x).mpr) with P s,
    exact ⟨P,s.1,λ x i,s.2.1 x ((covers x).mp i),s.2.2⟩ },
  exact necessary I C y
end

-- 无限名单中，只容许有界的做法类。它仍容许空类和二项析取。
def bounded (P : ℕ → Prop) := ∃ b, ∀ x, P x → x < b
-- 以正数表示内部做法，0 在外。逐个可以分开，却无任何有界类能包住全部正数。
theorem unbounded_list :
    bounded (λ _,false) ∧
    (∀ P Q, bounded P → bounded Q → bounded (λ x,P x ∨ Q x)) ∧
    single (λ x : ℕ,0 < x) bounded 0 ∧ ¬ shared (λ x : ℕ,0 < x) bounded 0 :=
begin
  refine ⟨⟨0,λ x p,false.elim p⟩,_,_,_⟩,
  { intros P Q p q, cases p with m hp, cases q with n hq,
    refine ⟨m+n,_⟩, intros x a, cases a with l r,
    exact nat.lt_of_lt_of_le (hp _ l) (nat.le_add_right _ _),
    exact nat.lt_of_lt_of_le (hq _ r) (nat.le_add_left _ _) },
  { intros x h, refine ⟨λ n,n = x,⟨x.succ,_⟩,rfl,_⟩,
    { intros n e, cases e, exact nat.lt_succ_self _ },
    { intro e, cases e, exact nat.lt_irrefl _ h } },
  { intro p, cases p with P s, cases s.1 with b h,
    have lt : b.succ < b := h _ (s.2.1 b.succ (nat.succ_pos _)),
    exact nat.lt_irrefl b.succ (nat.lt_of_lt_of_le lt (nat.le_succ b)) }
end
end limits
end LL3M90

/-
LL3-M91 | 从听来更安静，能推到见地和扎实程度都更高吗
局部 -
边界 71 79
对读 81
复查 -
论题 第三版序开头说攻击哲学越缺见地和扎实程度越受欢迎。结尾说较深入的参与较安静。即使先把两处当作同一批人的同一种比较，能由较安静判断两项都较好吗？
解释 i 和 g 分别给见地和扎实程度分级，Q x y 指 x 不比 y 喧闹。把 Q 暂设为允许并列的完全预序。第一读法仅在两项都严格提高时要求声音变小。第二读法在一项提高、另一项不退时便要求变小。
结论 第一读法只保证至少一项不差。要使每个合规排序都容许两项一起倒推，恰须两项分级的严格次序完全相同。第二读法下，给定一个合规的完全预序，能一起倒推的条件减为任两份成绩不交叉，允许单项并列。
见证 一项分成两级，另一项处处相同。人人一样安静符合第一条，却不能倒推。若只知某种攻击能得到附和，两份攻击同获附和就已容许两项俱高时照样喧闹。
译读 populär 是受欢迎，stiller nach außen 是对外更安静。把二者压成同一外在排序，是为了看即使作出这项让步能推出多少。
留白 西塞罗只写一种得到民众附和的可能，并未给出按程度比较的规律。等级、同一人群、完全排序均是检验者增加的条件。没有实测材料，不能从销量识别读者。参 LL3-TP3。
-/
namespace LL3M91

variables {X : Type} (i g : X → ℕ) (Q : X → X → Prop)

def ranking :=
  (∀ x y, Q x y ∨ Q y x) ∧ (∀ x y z, Q x y → Q y z → Q x z)
def strict_both := ∀ x y, i x < i y → g x < g y → ¬ Q x y
def back := ∀ x y, Q x y → i y ≤ i x ∧ g y ≤ g x
def lockstep := ∀ x y, i x < i y ↔ g x < g y
def by_grade (a : X → ℕ) (x y : X) := a y ≤ a x

-- 同一对自然数不能既严格升高又反向不降。
theorem incompatible {m n : ℕ} (h : m < n) (k : n ≤ m) : false :=
nat.lt_irrefl _ (nat.lt_of_lt_of_le h k)

-- 只知两项都严格提高时较安静，反推得到的直接结果为析取。
theorem one_grade (h : strict_both i g Q) (x y : X) (q : Q x y) :
    i y ≤ i x ∨ g y ≤ g x :=
begin
  cases nat.lt_or_ge (i x) (i y) with a b,
  { cases nat.lt_or_ge (g x) (g y) with c d, exact false.elim (h x y a c q), exact or.inr d },
  exact or.inl b
end

-- 只按单独一项排也能得到一个完全预序。
theorem grade_rank (a : X → ℕ) : ranking (by_grade a) :=
⟨λ x y,@nat.le_total (a y) (a x),λ x y z u v,nat.le_trans v u⟩

-- 要每个允许的次序都支持同时倒推，两项分级连并列处也必须一致。
theorem all_rankings :
    (∀ R, ranking R → strict_both i g R → back i g R) ↔ lockstep i g :=
begin
  split,
  { intro h,
    have pi := h _ (grade_rank i) (λ x y a b,incompatible a),
    have pg := h _ (grade_rank g) (λ x y a b,incompatible b),
    intros x y, split,
    { intro p, cases nat.lt_or_ge (g x) (g y) with a b, exact a,
      exact false.elim (incompatible p (pg x y b).1) },
    { intro p, cases nat.lt_or_ge (i x) (i y) with a b, exact a,
      exact false.elim (incompatible p (pi x y b).2) } },
  { intros s R r h x y q, split,
    { cases nat.lt_or_ge (i x) (i y) with a b,
      exact false.elim (h x y a ((s x y).mp a) q), exact b },
    { cases nat.lt_or_ge (g x) (g y) with a b,
      exact false.elim (h x y ((s x y).mpr a) a q), exact b } }
end

def improves (x y : X) := i x ≤ i y ∧ g x ≤ g y
def strict_one := ∀ x y, improves i g x y → (i x < i y ∨ g x < g y) → ¬ Q x y
def comparable := ∀ x y, improves i g x y ∨ improves i g y x

-- 第二种读法中，只要有弱改进加一项严格改进就算。任一合规的完全排序已经够检验。
theorem second (r : ranking Q) (h : strict_one i g Q) :
    back i g Q ↔ comparable i g :=
begin
  split,
  { intros b x y, cases r.1 x y with a c, exact or.inr (b _ _ a), exact or.inl (b _ _ c) },
  { intros c x y q, cases c x y with a b,
    { split,
      { cases nat.lt_or_ge (i x) (i y) with l k, exact false.elim (h x y a (or.inl l) q), exact k },
      { cases nat.lt_or_ge (g x) (g y) with l k, exact false.elim (h x y a (or.inr l) q), exact k } },
    exact b }
end

-- 若成绩可比，直接按两项都不低排便合规，第二读法的充分条件并非空话。
theorem realised (c : comparable i g) :
    ∃ R, ranking R ∧ strict_one i g R ∧ back i g R :=
begin
  refine ⟨λ x y,improves i g y x,⟨λ x y,c y x,_⟩,_,λ x y p,p⟩,
  { intros x y z a b, exact ⟨nat.le_trans b.1 a.1,nat.le_trans b.2 a.2⟩ },
  { intros x y a p q, cases p with l k,
    exact incompatible l q.1, exact incompatible k q.2 }
end

def binary (x : bool) : ℕ := cond x 1 0

-- 单项并列区分两条判准。全体同样安静是第一条允许的排序。
theorem ties :
    comparable binary (λ _,0) ∧ ¬ lockstep binary (λ _,0) ∧
    ranking (λ x y : bool,true) ∧ strict_both binary (λ _,0) (λ x y,true) ∧
    ¬ back binary (λ _,0) (λ x y,true) :=
begin
  refine ⟨_,_,⟨λ x y,or.inl trivial,λ x y z a b,trivial⟩,
    λ x y a g p,nat.lt_irrefl _ g,_⟩,
  { intros x y, cases @nat.le_total (binary x) (binary y) with a b,
    exact or.inl ⟨a,nat.le_refl 0⟩, exact or.inr ⟨b,nat.le_refl 0⟩ },
  { intro h, exact nat.lt_irrefl 0 ((h ff tt).mp (nat.succ_pos 0)) },
  { intro b, exact nat.not_succ_le_self 0 (b ff tt trivial).1 }
end

-- 两项都严格有别，而每份批评都得到同样的正面反应，任何严格反向比较均失败。
theorem applause :
    ∃ a : bool → ℕ, (∀ x, 0 < a x) ∧ ranking (λ x y,a x ≤ a y) ∧
      ¬ strict_both binary binary (λ x y,a x ≤ a y) :=
begin
  refine ⟨λ _,1,λ x,nat.succ_pos 0,⟨λ x y,or.inl (nat.le_refl 1),λ x y z u v,u⟩,_⟩,
  intro h, exact h ff tt (nat.succ_pos 0) (nat.succ_pos 0) (nat.le_refl 1)
end

end LL3M91

/-
LL3-M92 | 看见有敬意，自认值得敬重，和由科学赢得敬重
局部 45
边界 -
对读 43 47 75
复查 -
论题 在巴德尔的节引中，真诚的爱只及于自己看到受真诚敬重、又确认为值得敬重的对象。能据此断言，尚未由科学取得基于自由研究的敬重，便无人真诚地爱它吗？
解释 固定一种教义。R x 为 x 见它真受敬重，W x 为 x 确信其可敬。S 为它已经由科学按所述方式赢得敬重。A 为真诚地爱，L 为广义上爱。先取从爱到两项个人条件的必要性，再检验由公共条件的缺失能否一概排除爱。
结论 给定尚无 S，对一切满足个人条件的 A 都能排除有爱者，恰须没有同一人兼有 R 和 W。若坚持从存在真诚的爱者正面推出 S，恰须兼有两项者的存在足以给出 S。把爱扩大到包含 A 的任意 L，个人条件就不再能保证排除。
见证 两人各符合一项，找不到一个人兼有两项。可以无人真诚地爱而有人广义地爱。也可以观察和确认都具备，却没有科学赢得敬重这件事，个人条件仍许可此人真诚地爱。反向，条件全备仍许可实际无人爱。
译读 geachtet sieht 指看见它被敬重，als achtbar erkennt 指把它认作值得敬重。巴德尔第 X 页的否定带有 wahrhaft，序言节引在该处没印此词，理由句仍限定爱的方式。
留白 逐人条件是引文的一部分，S 也可能是论者独立提出的必要条件。这里问能否单靠理由句推出它，未把“只要还未”改写成历史定律，也未判断宗教实践事实上如何。参 LL3-TB。
-/
namespace LL3M92
variables {X : Type} (R W A L : X → Prop) (S : Prop)

def sincere_rule := ∀ x, A x → R x ∧ W x
def empty_love := ¬ ∃ x, A x
def both := ∃ x, R x ∧ W x

-- “尚未”在此作为给定阶段的事实。要对一切满足理由句的爱都作排除，须无同人兼备。
theorem exclusion (missing : ¬ S) :
    (∀ B, sincere_rule R W B → (¬ S → empty_love B)) ↔ ¬ both R W :=
begin
  split,
  { intro h, exact h (λ x,R x ∧ W x) (λ x p,p) missing },
  { intros h B r f p, cases p with x k, exact h ⟨x,r x k⟩ }
end

-- 不预设公共条件可判时，正面推出它同根据其缺失作排除是不同方向的论证。
theorem positive :
    (∀ B, sincere_rule R W B → (∃ x, B x) → S) ↔ (both R W → S) :=
begin
  split,
  { intro h, exact h (λ x,R x ∧ W x) (λ x p,p) },
  { intros h B r p, cases p with x k, exact h ⟨x,r x k⟩ }
end

-- 不给“尚未”的事实而只要求一个条件句，所需的是双重否定。
theorem negative :
    (∀ B, sincere_rule R W B → (¬ S → empty_love B)) ↔ (both R W → ¬ ¬ S) :=
begin
  split,
  { intros h b n, exact h (λ x,R x ∧ W x) (λ x p,p) n b },
  { intros h B r n p, cases p with x k, exact h ⟨x,r x k⟩ n }
end

-- 从否定式恢复正面结论足以另给公共事件的两分，不需任何人的爱可判。
theorem decided (d : S ∨ ¬ S) :
    (∀ B, sincere_rule R W B → (¬ S → empty_love B)) ↔
    (∀ B, sincere_rule R W B → (∃ x, B x) → S) :=
begin
  split,
  { intros h B r p, cases d with y n, exact y, exact false.elim (h _ r n p) },
  { exact λ h B r n p,n (h B r p) }
end

-- 扩到一般的爱时，至少要说明已有的爱如何给出真诚的爱。可以是同一人，也可以只给出其存在。
theorem extension :
    (empty_love A → empty_love L) ↔
    ((∃ x,L x) → ¬ ¬ ∃ x,A x) :=
⟨λ h p n,h n p,λ h n p,h p n⟩

-- 只给真爱是爱的一种，绝不足以把关于无人真爱的断言推广给一切爱。
theorem empty_subclass (x : X) :
    ∃ B D : X → Prop, sincere_rule R W B ∧ (∀ z, B z → D z) ∧ empty_love B ∧ (∃ z,D z) :=
begin
  refine ⟨λ _,false,λ z,z = x,λ z f,false.elim f,λ z f,false.elim f,_,⟨x,rfl⟩⟩,
  intro p, cases p with y h, exact h
end

-- 两种条件都有人满足却不在同一人身上，实际排除一切受限制的爱。
theorem split_people :
    ∃ R W : bool → Prop, (∃ x,R x) ∧ (∃ x,W x) ∧
      (∀ B,sincere_rule R W B → empty_love B) :=
begin
  refine ⟨λ x,x = tt,λ x,x = ff,⟨tt,rfl⟩,⟨ff,rfl⟩,_⟩,
  intros B r p, cases p with x k,
  have bad : tt = ff := (r x k).1.symm.trans (r x k).2, cases bad
end

variables {Y : Type} (see : X → Y → Prop) (respect Q : Y → Prop)
def observed (x : X) := ∃ y, see x y ∧ respect y
def won := ∃ y, Q y ∧ respect y

-- 另作一项试读。每位目击者看到的敬重来自某人，某人若有自由研究的特定资格才可作公共条件的证人。
-- 若要无论谁真有敬意都能完成这一步，必须让每个可能的有关见证人有资格，单点敬重即可试出。
theorem witnesses :
    (∀ C, both (observed see C) W → won C Q) ↔ ∀ x y, W x → see x y → Q y :=
begin
  split,
  { intros h x y b s, cases h (λ z,z = y) ⟨x,⟨y,s,rfl⟩,b⟩ with z p,
    exact p.2 ▸ p.1 },
  { intros h C p, cases p with x k, cases k.1 with y w,
    exact ⟨y,h x y k.2 w.1,w.2⟩ }
end

-- 两名不同的敬重候选人中，一位符合研究资格，另一位受目击。即使两种人都真有其人，仍可缺少所需公共见证。
theorem independent :
    ∃ C Q : bool → Prop, ∃ V : bool → bool → Prop, ∃ W B : bool → Prop,
      (∃ y,Q y) ∧ (∃ x,B x) ∧ sincere_rule (observed V C) W B ∧ ¬ won C Q ∧
      (∃ D,won D Q ∧ both (observed V D) W ∧
        ∃ A,sincere_rule (observed V D) W A ∧ empty_love A) :=
begin
  refine ⟨λ y,y = tt,λ y,y = ff,λ x y,x ≠ y,λ x,x = ff,λ x,x = ff,
    ⟨ff,rfl⟩,⟨ff,rfl⟩,_,_,⟨λ y,true,⟨ff,rfl,trivial⟩,⟨ff,⟨tt,_,trivial⟩,rfl⟩,
       ⟨λ _,false,λ x f,false.elim f,_⟩⟩⟩,
  { intros x h, cases h, refine ⟨⟨tt,_,rfl⟩,rfl⟩, intro e, cases e },
  { intro p, cases p with y h, have e := h.1.symm.trans h.2, cases e },
  { intro e, cases e },
  { intro p, cases p with x h, exact h }
end

end LL3M92

/-
LL3-M93 | “它为此唤出的”究竟是谁唤出的
局部 65
边界 -
对读 43 47 505 1671
复查 -
论题 第二版序的星注容许两种指代。一者由统一唤出诸原理而后有物质，另一者是物质唤出原理又让它们产生自己。若要一条有外来起点的解释，插入这些原理究竟做了什么？
解释 P 是中间者，M 是产物，B p 是 p 已独立接到所求起点。F p m 为 p 产生 m，C m q 为 m 唤出 q。只许从已接通者开始有限次交替使用这两种关系。另以 U 表示统一，并把 U 和所求根据的关系单列为 H。
结论 没有独立接通的中间者时，再多相互产生和唤出也不能给出这种解释。若所有解释都可缩到从一位已接通者直接产生，且对任意起点集成立，恰须每段“产生、唤出、再产生”都能由首位中间者单独完成。若由统一唤出，仍需说明统一与根据的联系。
见证 一项物质同一位原理互相指向，可以彼此有来源而没有独立起点。改让统一唤出就能构成另一条路，条件是承认其与根据的联系。两种原理、两项产物另给不能压缩的接力，显示增加中间者确有可能增大可从起点达到的范围。
译读 welche sie zu diesem Zwecke hervorrief 中，固定关系代词指诸原理，保留 sie 回指统一或物质两读。唤出与产生不能不加说明就合并成同一种因果词。
留白 有外来起点的有限说明只是一项要求。黑格尔还问整个环节怎样与神相关，巴德尔另诉诸反抗及恢复。图上的可达性没有说明任何一种立场为真，也没有证明一切中介都无解释力。参 LL3-TB。
-/
namespace LL3M93
variables {P M : Type} (B : P → Prop) (F : P → M → Prop) (C : M → P → Prop)

inductive linked : P → Prop
| given {p} : B p → linked p
| called {p m q} : linked p → F p m → C m q → linked q

def single (m : M) := ∃ p, B p ∧ F p m
def via (m : M) := ∃ p, linked B F C p ∧ F p m
def absorbs := ∀ p m q n, F p m → C m q → F q n → F p n

-- 有限说明确有起点。这里只从树的首项取证，不排斥别处还有圈。
theorem entrance {p : P} (pconn : linked B F C p) : ∃ a, B a :=
begin
  induction pconn with q v x m y old made call ih, exact ⟨q,v⟩, exact ih
end

-- 若无人在这条圈外先接通，圈内反复申引别人仍不能给出目标。
theorem no_start (none : ∀ p, ¬ B p) (m : M) : ¬ via B F C m :=
begin
  intro d, cases d with p v, cases entrance B F C v.1 with a h, exact none a h
end

-- 三步能缩并时，沿有限说明末端逐一缩并，可以找到一位本来就接通的中间者。
theorem shorten (h : absorbs F C) {p : P} (e : linked B F C p) :
    ∀ n, F p n → single B F n :=
begin
  induction e with t v x m y prev f c ih,
  { intros n r, exact ⟨t,v,r⟩ },
  { intros n r, exact ih n (h x m y n f c r) }
end

-- 反向只把第一位中间者列为起点，就能从所有解释均不增益推出三步能缩。
theorem collapse :
    (∀ D n, via D F C n ↔ single D F n) ↔ absorbs F C :=
begin
  split,
  { intros h p m q n f c r,
    have e : linked (λ x,x = p) F C q := linked.called (linked.given rfl) f c,
    cases (h (λ x,x = p) n).mp ⟨q,e,r⟩ with a u,
    exact u.1 ▸ u.2 },
  { intros h D n, split,
    { intro e, cases e with p v, exact shorten D F C h v.1 n v.2 },
    { intro w, cases w with p s, exact ⟨p,linked.given s.1,s.2⟩ } }
end

-- 把“统一唤出”同“统一已接到根据”分开。这里只问某一位受委任者确实能产生指定的一项。
theorem source (U : P → Prop) (H : Prop) (m : M) (who : ∃ p, U p ∧ F p m) :
    via (λ p,H ∧ U p) F C m ↔ H :=
begin
  split,
  { intro v, cases v with p r, cases entrance (λ p,H ∧ U p) F C r.1 with a s, exact s.1 },
  { intro h, cases who with p r, exact ⟨p,linked.given ⟨h,r.1⟩,r.2⟩ }
end

-- 即使各 p 都有人唤出，各 m 也都有生产者，仍可能一项都接不上根据。
theorem circle :
    ∃ f : unit → unit → Prop, ∃ c : unit → unit → Prop,
      (∀ p, ∃ m, c m p) ∧ (∀ m, ∃ p, f p m) ∧
      (∀ m, ¬ via (λ _,false) f c m) ∧ (∀ m, via (λ _,true) f c m) :=
begin
  refine ⟨λ _ _,true,λ _ _,true,λ p,⟨(),trivial⟩,λ m,⟨(),trivial⟩,_,_⟩,
  { exact no_start _ _ _ (λ p h,h) },
  { exact λ m,⟨(),linked.given trivial,trivial⟩ }
end

-- 只让第一位接通，各自产生自己的产物。首件唤出另一位，第二件因而新可得。
theorem relay :
    ∃ D : bool → Prop, ∃ f c : bool → bool → Prop,
       via D f c tt ∧ ¬ single D f tt ∧ ¬ via D f (λ _ _,false) tt :=
begin
  refine ⟨λ x,x = ff,λ x y,x = y,λ m q,m = ff ∧ q = tt,
    ⟨tt,linked.called (linked.given (show ff = ff,from rfl)) (show ff = ff,from rfl) ⟨rfl,rfl⟩,rfl⟩,_,_⟩,
  { intro h, cases h with p t, have e := t.1.symm.trans t.2, cases e },
  { intro h, cases h with p k, cases k with z e, cases e,
    cases z with a r b m q old f bad,
    { cases r }, exact bad }
end

end LL3M93

/-
LL3-M94 | 自因定义、不可设想其不在、现实有实例
局部 603
边界 -
对读 581 585 1397 1401
复查 583
论题 §76 第二项注把“神是实体、实体是自因”缩写为概念与存在不可分。斯宾诺莎《伦理学》I.11 第一证实际需要哪些步骤？把自因定义的哪一半直接带入会改变答案？能否随之推出眼下有实例？
解释 S 是所谈内容被规定为实体，O 是由他物产生，C 是自因，E 是本质涵有存在，K 是可设想它不在。五个许可标记管辖定义六在此的用法、命题六推论、命题七中额外写明的过渡、定义一前半和公理七。第二步把 K 试释为在可设想范围内有一个无实例情形。
结论 只取定义一前半时，对任意五个命题均能排除 K，恰要求五项许可合取不可否认。若各许可可判就五项都要有。若直接给 C 到非 K，后两步可删。模型还刻画了何时能由不可能缺例进入当前有例，区分反证与正面判断。
见证 在允许设想的唯一情形里有实例，眼下却无。反证的结论仍可成立。另有两个不同的候选项都满足第一条路线，排除缺例用不到实体唯一性。两个例子均不声称满足全部《伦理学》。
译读 将 involvit 译“涵有”。“设想它不在”不同于“没有设想它在”。这里选取假设它不在会导致矛盾的读法。每个标记只开启某条规则，不许预先用唯一性或其他证明来补足。
留白 没有从实体定义单独推出自因。将不能由他物产生通到自因、把不能设想不在通到必然存在都须解释。可设想情形和现实实例是本研究的鉴别工具。无意把原作读成已具备这套语义。见 LL3-T076。
-/
namespace LL3M94
section first
variables {S O C E K : Prop}
-- 从不由他物产生到自因，把“故”字承担的规则单独列出。
theorem seventh (out : S → ¬ O) (turn : S → ¬ O → C) (front : C ↔ E) :
    S → E :=
λ s,front.mp (turn s (out s))

-- 第一证的反证段只用所属、命题七和公理七，未用其他实体不存在。
theorem first_proof (g : S) (p : S → E) (a : K → ¬ E) : ¬ K :=
λ k,a k (p g)

-- 若把定义一的另一种说明用作规则，就能缩短到这里。
theorem shorter (g : S) (out : S → ¬ O) (turn : S → ¬ O → C)
    (back : C → ¬ K) : ¬ K :=
back (turn g (out g))
end first

section permits
variables (d6 p6 step d1 a7 : Prop)
def enough :=
  ∀ S O C E K : Prop,
    (d6 → S) → (p6 → S → ¬ O) → (step → S → ¬ O → C) →
    (d1 → (C ↔ E)) → (a7 → K → ¬ E) → ¬ K

-- 把每条规则都设成可动用或未动用。对这张规则表给出充要条件，包括未能判明许可时。
theorem exact_support :
    enough d6 p6 step d1 a7 ↔ ¬ ¬ (d6 ∧ p6 ∧ step ∧ d1 ∧ a7) :=
begin
  split,
  { intro h,
    let body := d6 ∧ (¬ ¬ p6) ∧ step,
    refine h d6 (¬ p6) body (body ∧ d1) (¬ (d6 ∧ p6 ∧ step ∧ d1 ∧ a7))
       (λ x,x) (λ p _ n,n p) (λ z s o,⟨s,o,z⟩)
       (λ b,⟨λ c,⟨c,b⟩,λ e,e.1⟩) _,
    exact λ a k e,e.1.2.1 (λ p,k ⟨e.1.1,p,e.1.2.2,e.2,a⟩) },
  { intros h S O C E K g out turn front law k, apply h, intro all,
    exact first_proof (g all.1)
      (seventh (out all.2.1) (turn all.2.2.1) (front all.2.2.2.1))
      (law all.2.2.2.2) k }
end

-- 当启用情况能核定，任删一个入口都不再保证普遍有效。
theorem checklist (dec : (d6 ∧ p6 ∧ step ∧ d1 ∧ a7) ∨ ¬ (d6 ∧ p6 ∧ step ∧ d1 ∧ a7)) :
    enough d6 p6 step d1 a7 ↔ d6 ∧ p6 ∧ step ∧ d1 ∧ a7 :=
begin
  have rule := exact_support d6 p6 step d1 a7,
  split,
  { intro g, cases dec with h n, exact h, exact false.elim (rule.mp g n) },
  { exact λ h,rule.mpr (λ n,n h) }
end
end permits

-- 两个标记都满足这一段的规则。它们可以不同，结论均成立。
theorem no_uniqueness :
    ∃ S O C E K : bool → Prop, (∀ x, S x) ∧ (∀ x, S x → ¬ O x) ∧
      (∀ x, S x → ¬ O x → C x) ∧ (∀ x, C x ↔ E x) ∧
      (∀ x, K x → ¬ E x) ∧ (∀ x, ¬ K x) ∧ (∃ x y, S x ∧ S y ∧ x ≠ y) :=
begin
  refine ⟨λ _,true,λ _,false,λ _,true,λ _,true,λ _,false,λ _,trivial,λ _ _ o,o,
    λ _ _ _,trivial,λ _,iff.rfl,λ _ k _,k,λ _ k,k,ff,tt,trivial,trivial,_⟩,
  intro e, cases e
end

section actual
variables {W : Type} (R : W → Prop) (now : W)
def absent (A : W → Prop) := ∃ w, R w ∧ ¬ A w

-- 不存在可想的缺例，与每个可想情形下都不能否认有例，构造性地等价。
theorem unpack (A : W → Prop) :
    (¬ absent R A) ↔ ∀ w, R w → ¬ ¬ A w :=
begin
  split,
  { exact λ n w r h,n ⟨w,r,h⟩ },
  { intros h a, cases a with w s, exact h w s.1 s.2 }
end

-- 对眼下实例判断能消去双重否定时，全称转移恰需不能排除当前在范围内。
theorem actual_test :
    (∀ A : W → Prop, (¬ ¬ A now → A now) → ¬ absent R A → A now)
    ↔ ¬ ¬ R now :=
begin
  split,
  { intro f,
    refine f (λ w,¬ ¬ R w) (λ d n,d (λ h,h n)) _,
    intro a, cases a with w p, exact p.2 (λ n,n p.1) },
  { intros h A stable impossible, apply stable, intro neg,
    exact h (λ r,impossible ⟨now,r,neg⟩) }
end

-- 换成正面给出所有实例的版本，普遍转移的条件相应加强。
theorem positive_test :
    (∀ A : W → Prop, (∀ w, R w → A w) → A now) ↔ R now :=
⟨λ f,f R (λ _ r,r),λ r A h,h now r⟩

-- 所有可设想情形都满足，且至少有一个，仍可能当前缺例。
theorem missed_now :
    ∃ R A : bool → Prop, (∃ w, R w) ∧ (∀ w, R w → A w) ∧
        (¬ absent R A) ∧ ¬ A ff :=
begin
  refine ⟨λ w,w=tt,λ w,w=tt,⟨tt,rfl⟩,λ _ r,r,_,_⟩,
  { intro h, cases h with w s, exact s.2 s.1 },
  { intro h, cases h }
end
end actual
end LL3M94

/-
LL3-M95 | 同些属性表达本质和存在，怎样才足以认同
局部 -
边界 603
对读 583 1117 1397 1403
复查 -
论题 §76 注称《伦理学》I.20 的证明也是多余的。若只保留 I.20 所说属性对本质和存在的双重表达，从两列的相同能直接推到所表达者同一吗？这一步和 I.11 的反证负担有何不同？
解释 固定谈论神的全部属性。F i y 说属性 i 表达 y。C i y 说 i 在这里构成 y。e 表本质角色，x 表存在角色。把定义四所作说明应用于 e，把命题十九和定义八的结果应用于 x。分两次试验能否把表达改写成构成，以及全部属性联合起来是否唯一决定所构成者。
结论 给定 F 对 e、x 均完整且 C 对 e 完整。若 C 完整者至多一个，认同 e 与 x 恰需能在 x 处把各项表达提升为构成。若要求对所有完整表达者都能认同，则其精确条件是在这些对象上能作这项提升，且其中 C 完整者至多一个。
见证 两列都表达完整。可使一列只被部分属性构成，从而保住构成的唯一性。也可让两列都被全部属性构成而保住提升。每次都能令两列属于不同对象。另有一表在完整表达者上成功，另两列的构成面貌却完全相同。
译读 准确区分 exprimunt、explicant 和 constituit。在小模型里暂将前两词合成表达，保留第三词作构成。用同一对象作结论比相互蕴涵更强，也比已有存在实例不同。
留白 将本质、存在放入共同的角色域，并容许两个不可区分的项，是检验一种读法的代价。原书也可以把属性的实在构成关系理解得强到排除这些表。没有把表说成斯宾诺莎的本体论。见 LL3-T076。
-/
namespace LL3M95
variables {I X : Type} (F C : I → X → Prop)
def full (R : I → X → Prop) (y : X) := ∀ i, R i y
def up (y : X) := ∀ i, F i y → C i y
def joint := ∀ y z, full C y → full C z → y = z
def limited :=
  ∀ y z, full F y → full F z → full C y → full C z → y = z

-- 固定两个角色，只在它们身上试验。要从提升推到同一，有一个单独的唯一性条件。
theorem at_pair (e x : X) (fe : full F e) (fx : full F x) (ce : full C e)
    (unique : limited F C) : e = x ↔ up F C x :=
begin
  split,
  { intro h, cases h, exact λ i _,ce i },
  { exact λ u,unique e x fe fx ce (λ i,u i (fx i)) }
end

-- 固定本质角色，允许替换所有合乎表达要求的存在角色，不必先假设整个域都可辨。
theorem test_all (e : X) (fe : full F e) (ce : full C e) :
    (∀ x, full F x → e = x) ↔
    ((∀ x, full F x → up F C x) ∧ limited F C) :=
begin
  split,
  { intro h, split,
    { intros x f, have p := h x f, cases p, exact λ i _,ce i },
    { exact λ y z a b _ _,(h y a).symm.trans (h z b) } },
  { exact λ h x fx,(at_pair F C e x fe fx ce h.2).mpr (h.1 x fx) }
end

-- 全域可辨足以保证受限的唯一性，实际只用到了两列都是完整构成。
theorem stronger (h : ∀ x y, (∀ i, C i x ↔ C i y) → x = y) :
    limited F C :=
λ x y _ _ a b,h x y (λ i,⟨λ _,b i,λ _,a i⟩)

-- 两列都完整表达，甚至存在角色有一个构成属性，可是第二个属性不能随表达而提升。
theorem partial :
    ∃ F C : bool → bool → Prop, full F ff ∧ full F tt ∧ full C ff ∧
      joint C ∧ C tt tt ∧ ¬ up F C tt ∧ ff ≠ tt :=
begin
  refine ⟨λ i x,true,λ i x,i=ff → x=ff,λ _,trivial,λ _,trivial,
    λ _ _,rfl,λ y z a b,(a ff rfl).trans (b ff rfl).symm,_,_,_⟩,
  { intro p, cases p },
  { intro u, have a : tt = ff := u ff trivial rfl, cases a },
  { intro p, cases p }
end

-- 两列既完整表达又完整构成，仍可有两个对象。属性可取任意多项。
theorem two_roles (J : Type) :
    ∃ F C : J → bool → Prop, (∀ y, full F y ∧ full C y ∧ up F C y) ∧
      ¬ limited F C ∧ ff ≠ tt :=
begin
  refine ⟨λ _ _,true,λ _ _,true,λ _,⟨λ _,trivial,λ _,trivial,λ _ _,trivial⟩,_,_⟩,
  { intro h, have a := h ff tt (λ _,trivial) (λ _,trivial) (λ _,trivial) (λ _,trivial),
    cases a },
  { intro p, cases p }
end

-- 要求每个不相干的项都能从构成中辨出，或全域至多一个完整构成者，均属过强。
theorem only_here :
    ∃ F C : bool → ℕ → Prop, full F 0 ∧ full C 0 ∧
      (∀ y, full F y → 0 = y) ∧ ¬ joint C ∧
      (∃ y z, y ≠ z ∧ ¬ full F y ∧ ¬ full F z ∧ (∀ i, C i y ↔ C i z)) :=
begin
  refine ⟨λ _ n,n=0,λ _ _,true,λ _,rfl,λ _,trivial,
    λ y h,(h ff).symm,_,⟨1,2,_,_,_,λ _,iff.rfl⟩⟩,
  { intro h, have bad := h 0 1 (λ _,trivial) (λ _,trivial), cases bad },
  { intro p, cases p },
  { intro h, have e : (1:ℕ) = 0 := h ff, cases e },
  { intro h, have e : (2:ℕ) = 0 := h ff, cases e }
end
end LL3M95

/-
LL3-M96 | 一条由此例学到的大前提能否先让此例成立
局部 581
边界 -
对读 521 525 575 585 591 1237
复查 519
论题 §64 与 §76 把我思和思者在相联，问它能否首次由一个三段论取得。假使大前提的习得要以眼下这一例为必要材料，可否先用这条大前提给这一例提供它还没有的根据？
解释 每个 i 是某人某时的一次个别判断，思的发生已作为该例的条件。D i 表它已经另有根据。S p i 是要取得原则 p 先要有此例根据，T p i 是已有 p 后可用于此例。允许分层推导，只认有有限层数上界的推导。学习和应用被合并成一步。
结论 若有一批起初无据的例子，每条能用于其中一例的原则都至少需要这批中的一例，它们便全不能由这种推导取得。只有一条原则时，任意多层能获得的恰是开头已有的，加上在全部材料本来已有时可直接应用原则的。并不排除事后把它写成有效推论。
见证 一条原则需要此例也适用于此例，不能凭空起步。另加一条可以从别的例子学得的原则，就能先在第一层补出这个缺口，第二层再扩展到第三例。另给两个情形，每次思者当时都有，却不能由一次思推出日后仍在。
译读 优先性暂释为取得根据的先后。大前提是“凡思者都在”。不从 ergo 一个词就判为三段论。承认能写出推论，与它就是最初认识这件事的手续有别。
留白 S 把某例当成不可缺的学习材料，强于一般地说观念可从个别经验形成。D 可来自直接把握或其他来源，不能从未用这条推论就推出绝对直接。此处不裁定雅可比是否历史上重复笛卡尔。见 LL3-T076。
-/
namespace LL3M96
variables {I P : Type} (D : I → Prop) (S T : P → I → Prop)

def level : ℕ → I → Prop
| 0 i := D i
| (n+1) i := D i ∨ ∃ p, T p i ∧ ∀ j, S p j → level n j
def earned (i : I) := ∃ n, level D S T n i

-- 已有的根据可以带到较后阶段，也允许一次推法需用不止一个例子。
theorem later (n : ℕ) (i : I) :
    level D S T n i → level D S T (n+1) i :=
begin
  induction n with n h generalizing i,
  { exact λ d,or.inl d },
  { intro a, cases a with d r,
    exact or.inl d,
    cases r with p b, exact or.inr ⟨p,b.1,λ j s,h j (b.2 j s)⟩ }
end

-- 任一种能抵达这批个别例的原则都先要用到其中一例，就无法把它们全无根据的局面打破。
theorem barrier (B : I → Prop) (start : ∀ i, B i → ¬ D i)
    (loop : ∀ p i, B i → T p i → ∃ j, B j ∧ S p j) :
    ∀ i, B i → ¬ earned D S T i :=
begin
  intros i b t, cases t with n a, induction n with n h generalizing i,
  { exact start i b a },
  { cases a with d r,
    exact start i b d,
    cases r with p e, cases loop p i b e.1 with j v,
    exact h j v.1 (e.2 j v.2) }
end

-- 若每条据称能建立本例的原则都先要本例，给出的任何推导中必可取出本例的独立根据。
theorem needs_itself (i : I) (needs : ∀ p, T p i → S p i) :
    earned D S T i ↔ D i :=
begin
  split,
  { intro t, cases t with n a, induction n with n h,
    { exact a },
    { cases a with d r, exact d, cases r with p v,
      exact h (v.2 i (needs p v.1)) } },
  exact λ d,⟨0,d⟩
end

section single
variables (A U : I → Prop)
-- 只用一个全称前提时，可查清一切有限层推导到底能多得哪些个别例。
theorem one_rule (i : I) :
    earned D (λ _ : unit,A) (λ _,U) i ↔ D i ∨ U i ∧ ∀ j, A j → D j :=
begin
  split,
  { intro t, cases t with n a, induction n with n h generalizing i,
    { exact or.inl a },
    { cases a with d r, exact or.inl d, cases r with p e,
      refine or.inr ⟨e.1,_⟩, intros j m,
      cases h j (e.2 j m) with d v,
      exact d, exact v.2 j m } },
  { intro a, cases a with d r, exact ⟨0,d⟩,
    exact ⟨1,or.inr ⟨(),r.1,r.2⟩⟩ }
end

-- 当个别例已另有根据时，全称前提仍可用于事后复述，即使学习它需要同一例子。
theorem after (i : I) (d : D i) :
    (∃ p : unit, (λ _ : unit, i = i) p ∧ ∀ j, j = i → D j) ∧
    level D (λ _ : unit,λ j,j=i) (λ _ j,j=i) 1 i :=
begin
  have a : ∀ j, j = i → D j := λ j e,e.symm ▸ d,
  exact ⟨⟨(),rfl,a⟩,or.inr ⟨(),rfl,a⟩⟩
end
end single

-- 大前提之一确需先有第 1 例。另一原则可由第 0 例独立取得，故第 2 例在第二层才可得。
theorem two_steps :
    ∃ D : ℕ → Prop, ∃ S T : bool → ℕ → Prop,
      S tt 1 ∧ T tt 1 ∧ (¬ D 1) ∧ level D S T 1 1 ∧
      (¬ level D S T 1 2) ∧ level D S T 2 2 :=
begin
  let d := λ n : ℕ,n=0,
  let s := λ (p : bool) (n : ℕ),n = (if p then 1 else 0),
  let t := λ (p : bool) (n : ℕ),p=tt ∨ n=1,
  have first : level d s t 1 1 := or.inr ⟨ff,or.inr rfl,λ j e,e⟩,
  refine ⟨d,s,t,rfl,or.inl rfl,_,first,_,_⟩,
  { intro a, cases a },
  { intro a, cases a with e r, cases e, cases r with p v,
    cases v.1 with eq bad,
    { cases eq, have x : (1:ℕ)=0 := v.2 1 rfl, cases x },
    cases bad },
  { refine or.inr ⟨tt,or.inl rfl,_⟩, intros j e, change j = 1 at e,
    cases e, exact first }
end

-- 思与思者同一时点的联系，并不单独许诺跨时段的持续存在。
theorem time_index :
    ∃ Think Be : bool → Prop, (∀ t, Think t → Be t) ∧ Think ff ∧ ¬ Be tt :=
begin
  refine ⟨λ t,t=ff,λ t,t=ff,λ _ a,a,rfl,_⟩,
  intro p, cases p
end
end LL3M96

/-
LL3-M97 | 外物可能不在，眼前这看法就一定错吗
局部 -
边界 585
对读 519 581 583 603
复查 -
论题 §76 第三项把感性直接意识的错误、外物的偶然易逝和存在与概念可分放在一处。即使某件外物可能不在，是否就存在感受完全不变而这一判断落空的情形？这和判定眼下已错隔了几步？
解释 w 为当前，B 为不违背一般可能性的情形，S 为不改变当前感受的情形。P 是“此物在”的判断内容，允许随情形而变。另给自反传递的 T，规定从 u 到 v 时被允许的肯定判断须保持。只考虑当前真的判断以免偷用已错情形。
结论 假定当前也在 S。对所有保 T 的肯定判断，从 B 内有落空例推到 S 内亦有落空例，充分条件是每个 B 点都能由某个 S 点沿 T 到达。T 可判时也必要。若只让 T 表同一点，就退化为 B 包含在 S 中。已有同感受落空例仍不推出当下已错。
见证 两个情形，一处真一处假。感受能辨时，外物的偶然性不能使当前错，甚至不能破坏同感受下的可靠性。感受不能辨时，按原样会有落空的可能而当前为真。另给三种情形，限制表达后无须每个 B 点都在 S 内，且确有可能落空的判断。
译读 可分开取 trennbar，感官上的受骗与误判分读 Täuschung 和 Irrtum。这里只试“从存在非必然到感性不能担保”的较弱过渡。黑格尔的 Schein 与全部的哲学真理论不由这组词译完。
留白 原段没有单独写明从偶然到错误的演绎次序。作为直接意识是否足以承担真理和某一时刻的报告是否属实，须分开。T、S、B 是重构参数。本节并未从笛卡尔论梦推出黑格尔的第三项。见 LL3-T076。
-/
namespace LL3M97
variables {X : Type} (T : X → X → Prop) (w : X) (B S : X → Prop)
def keeps (P : X → Prop) := ∀ x y, T x y → P x → P y
def fails (D P : X → Prop) := ∃ x, D x ∧ ¬ P x
def fragile :=
  ∀ P, keeps T P → P w → fails B P → fails S P
def reaches := ∀ y, B y → ∃ x, S x ∧ T x y

-- 删去与当前感受不相容的情形以后，若每个潜在落空点都有相容的前驱，就不会丢失全部落空例。
theorem sufficient (h : reaches T B S) : fragile T w B S :=
begin
  intros P mono now q, cases q with y hy, cases h y hy.1 with x hx,
  exact ⟨x,hx.1,λ p,hy.2 (mono x y hx.2 p)⟩
end

-- 反过来，用“无法到达某指定地点”作肯定内容。它沿 T 保持，能暴露遗漏。
theorem criterion (rw : S w) (r : ∀ x, T x x)
    (t : ∀ x y z, T x y → T y z → T x z) (d : ∀ x y, T x y ∨ ¬ T x y) :
    fragile T w B S ↔ reaches T B S :=
begin
  refine ⟨_,sufficient T w B S⟩,
  intros f y b, cases d w y with a n,
  { exact ⟨w,rw,a⟩ },
  { have h : keeps T (λ x,¬ T x y) := λ x v u k j,k (t x v y u j),
    cases f _ h n ⟨y,b,λ a,a (r y)⟩ with v e,
    cases d v y with a no,
    exact ⟨v,e.1,a⟩, exact false.elim (e.2 no) }
end

-- 无内容限制并可判两点是否相同时，要求实际包含所有一般情形。
theorem no_restriction (rw : S w) (dec : ∀ x y : X, x = y ∨ x ≠ y) :
    fragile (=) w B S ↔ ∀ x, B x → S x :=
begin
  have p := criterion (=) w B S rw (λ _,rfl) (λ x y z a b,a.trans b) dec,
  split,
  { intros a x h, cases p.mp a x h with y e,
    exact e.2 ▸ e.1 },
  { exact λ a,p.mpr (λ x b,⟨x,a x b,rfl⟩) }
end

-- 一张判断表，先让感受区分两个情形，再让感受相同。实际判断的真值保持不变。
theorem contrast :
    ∃ B U V P : bool → Prop,
      U tt ∧ V tt ∧ P tt ∧ fails B P ∧ (∀ y, U y → P y) ∧
      ¬ fails U P ∧ fails V P ∧ ¬ fragile (=) tt B U ∧ fragile (=) tt B V :=
begin
  let P := λ b : bool,b=tt,
  have a : fails (λ _ : bool,true) P := ⟨ff,trivial,by intro e; cases e⟩,
  refine ⟨λ _,true,P,λ _,true,P,rfl,trivial,rfl,a,λ y p,p,_,a,_,λ Q _ _ h,h⟩,
  { intro h, cases h with y e, exact e.2 e.1 },
  { intro f,
    have m : keeps (=) P := λ x y e p,e ▸ p,
    cases f P m rfl a with y s, exact s.2 s.1 }
end

-- B 取 0、1、2，S 只取 0、1。用不等式规定保真方向，当前为 1，判断为正数。
theorem constrained :
    ∃ B S P : ℕ → Prop, B 2 ∧ ¬ S 2 ∧ S 1 ∧ P 1 ∧ keeps (≤) P ∧
      fails B P ∧ fails S P ∧ fragile (≤) 1 B S :=
begin
  let B := λ n : ℕ,n≤2,
  let S := λ n : ℕ,n≤1,
  let P := λ n : ℕ,0<n,
  have a : reaches (≤) B S := λ n _,⟨0,nat.zero_le _,nat.zero_le _⟩,
  exact ⟨B,S,P,nat.le_refl _,nat.lt_irrefl 1,nat.le_refl _,nat.succ_pos _,
    λ x y p t,nat.lt_of_lt_of_le t p,⟨0,nat.zero_le _,nat.lt_irrefl _⟩,
    ⟨0,nat.zero_le _,nat.lt_irrefl _⟩,sufficient _ _ _ _ a⟩
end
end LL3M97

/-
LL3-M98 | 两种语言共有内容，谁能从一端读出另一端
局部 43
边界 53
对读 41 47 75 97 99
复查 -
论题 第二版序同时说同一内容、两种语言、宗教可离哲学而哲学包含宗教。能否只凭内容相同推出这个方向，或推出每一种表达都可无损地换成另一种？
解释 先用 R、C 表在同一处境中是否有宗教或哲学活动，K 为它们各自涉及的内容。再在另一层以 f、g 记录某一内容怎样呈现。若由 f 能重判一切仅依 g 所作的判断，暂称 f 能读出 g。判断不限制可定义性。不假定能从同一内容还原每一种说法。
结论 只知哲学活动的主体和内容两张名单时，任意符合两表的配对都在宗教范围内，恰须宗教方面容纳这两张名单的全部交叉配对。就呈现而言，能重判一切恰要求 f 不合并 g 能分开的例。一个方向已经成立时，另一路有明确反例恰可用一项 g 相同而 f 有别的实例来说明（在可判且可列全的范围）。
见证 两种活动的内容范围相等，持有者也都相同，具体内容却在两人间恰好对调。另造两位主体有同一内容，只有一位进行哲学活动。再给一个保有两种不同公共内容的记录，保留较细一项才可单向还原。只改变公共内容的编码，也可能两向都行。
译读 从 derselbe 的同一说法，不能径直抹去 Gehalt、Sprache 和 in sich schließt 三层差别。这里分别问内容、活动、表达。所谓包含先试两种弱读法。末页所谓理解自己和另一形态，还可能要求随同展开。
留白 由活动的人或情形统计包含，是给原文的最低限度外延试读。它没有解释精神如何在另一形态中包含自身。可重判也比理解窄。荷马的双称谓只给比方，不能证明两种语言可逆或哪种更真。见 LL3-TP2B。
-/
namespace LL3M98
section use
variables {X K : Type} (R C : X → K → Prop)
def has (F : X → K → Prop) (x : X) := ∃ k, F x k
def range_same := ∀ k, (∃ x, R x k) ↔ ∃ x, C x k
def bearers := ∀ x, has C x → has R x
def together := ∀ x k, C x k → R x k

-- 把哲学活动的主体归入另一范围以后，还须在同一主体处核对内容，才能逐内容说包含。
theorem local_use :
    together R C ↔ bearers R C ∧
      (∀ x, has R x → has C x → ∀ k, C x k → R x k) :=
begin
  split,
  { intro a, refine ⟨_,λ x _ _ k c,a x k c⟩, intros x h, cases h with k b,
    exact ⟨k,a x k b⟩ },
  { exact λ a x k c,a.2 x (a.1 x ⟨k,c⟩) ⟨k,c⟩ k c }
end

def appears (Q : X → K → Prop) (k : K) := ∃ x, Q x k
def margins (U : X → K → Prop) := (∀ x,has C x ↔ has U x) ∧ range_same C U

-- 只知主体和内容两张名单时，允许重新配对。凡与两表相符都满足包含，恰须另一关系包下整张矩形。
theorem every_assignment :
    (∀ U, margins C U → together R U) ↔
    ∀ x k, has C x → appears C k → R x k :=
begin
  split,
  { intro h, let box := λ x k,has C x ∧ appears C k,
    have m : margins C box,
    { split,
      { intro x, split,
        { intro s, cases s with k e, exact ⟨k,⟨k,e⟩,⟨x,e⟩⟩ },
        { intro s, cases s with k e, exact e.1 } },
      { intro k, split,
        { intro s, cases s with x e, exact ⟨x,⟨k,e⟩,⟨x,e⟩⟩ },
        { intro s, cases s with x e, exact e.2 } } },
    exact λ x k a b,h box m x k ⟨a,b⟩ },
  { exact λ h U m x k e,h x k ((m.1 x).mpr ⟨k,e⟩) ((m.2 k).mpr ⟨x,e⟩) }
end

-- 公共内容、主体两张名单都相同，却没有逐内容包含，两个方向同样失败。
theorem reversed :
    ∃ R C : bool → bool → Prop, range_same R C ∧ bearers R C ∧ bearers C R ∧
      (¬ together R C) ∧ ¬ together C R :=
begin
  refine ⟨λ x k,x=k,λ x k,x=bnot k,
    λ k,⟨λ _,⟨bnot k,rfl⟩,λ _,⟨k,rfl⟩⟩,λ x _,⟨x,rfl⟩,_,_,_⟩,
  { intros x _, cases x, exact ⟨tt,rfl⟩,exact ⟨ff,rfl⟩ },
  { intro h, have bad : ff=tt := h ff tt rfl, cases bad },
  { intro h, have bad : ff=tt := h ff ff rfl, cases bad }
end

-- 逐内容包含、同范围与另一方向的失败可以同时实现。
theorem uneven :
    ∃ R C : bool → bool → Prop, range_same R C ∧ together R C ∧
      (∃ x, has R x ∧ ¬ has C x) ∧ (∃ x, has C x) :=
begin
  refine ⟨λ x k,true,λ x k,x=tt,
    λ k,⟨λ _,⟨tt,rfl⟩,λ _,⟨tt,trivial⟩⟩,λ x k _,trivial,
    ⟨ff,⟨ff,trivial⟩,_⟩,⟨tt,tt,rfl⟩⟩,
  intro h, cases h with k bad, cases bad
end
end use

section reading
variables {X A B : Type} (f : X → A) (g : X → B)
def reads :=
  ∀ P : B → Prop, ∃ Q : A → Prop, ∀ x, Q (f x) ↔ P (g x)
def refines := ∀ x y, f x = f y → g x = g y

-- 任给一个只依 g 的问题，无须挑选任何固定的翻译词也可构造 f 上的回答。
theorem criterion : reads f g ↔ refines f g :=
begin
  split,
  { intros h x y e, cases h (λ b,g x=b) with Q q,
    have a := (q x).mpr rfl, rw [e] at a, exact (q y).mp a },
  { intros h P,
    refine ⟨λ a,∃ y, f y = a ∧ P (g y),_⟩,
    intro x, split,
    { intro u, cases u with y e, exact (h y x e.1) ▸ e.2 },
    { exact λ p,⟨x,rfl,p⟩ } }
end

-- 若另给每个实际词的示例，就能选出统一译法。译法只在用到的词上唯一。
theorem dictionary (r : A → X) (sample : ∀ a, f (r a) = a) (h : reads f g) :
    ∃ d : A → B, (∀ x, d (f x)=g x) ∧ ∀ u : A → B, (∀ x,u (f x)=g x) → ∀ a,u a=d a :=
begin
  refine ⟨λ a,g (r a),λ x,(criterion f g).mp h _ x (sample _),_⟩,
  intros u p a, have e := p (r a), rw [sample] at e, exact e
end

-- 反方向失败的正面见证给出一个确切无法保存的问题。
theorem witness (x y : X) (e : g x = g y) (n : f x ≠ f y) :
    (¬ reads g f) ∧ ¬ ∃ Q : B → Prop, ∀ z,Q (g z) ↔ f z = f x :=
begin
  refine ⟨λ h,n ((criterion g f).mp h _ _ e),_⟩,
  intro s, cases s with Q p, have a := (p x).mpr rfl, rw [e] at a,
  exact n ((p y).mp a).symm
end

-- 在任意一份有序清单内用逐点判定找出一个实在冲突，或确认全表无冲突。
theorem search {Y : Type} (p q : Y → Prop) (d : ∀ y,p y ∨ q y) (l : list Y) :
    (∀ y ∈ l,p y) ∨ (∃ y, q y) :=
begin
  induction l with a s h,
  { left, intros y e, exact false.elim (list.not_mem_nil y e) },
  { cases d a with u v,
    { cases h with good bad,
      { left, intros y e, cases (list.mem_cons_iff _ _ _).mp e with m r,
        cases m, exact u, exact good y r },
      exact or.inr bad },
    exact or.inr ⟨a,v⟩ }
end

-- 可判等且所有候选对已列全时，逆向失败恰有可指出的同 g 异 f 实例。
theorem dichotomy (a : ∀ x y,f x=f y ∨ f x ≠ f y) (b : ∀ x y,g x=g y ∨ g x ≠ g y)
    (l : list (X × X)) (all : ∀ x y,(x,y) ∈ l) :
    (¬ reads g f) ↔ ∃ x y, g x = g y ∧ f x ≠ f y :=
begin
  let safe := λ z : X × X, g z.1 = g z.2 → f z.1 = f z.2,
  let bad := λ z : X × X, g z.1 = g z.2 ∧ f z.1 ≠ f z.2,
  have d : ∀ z, safe z ∨ bad z,
  { intro z, cases b z.1 z.2 with s v,
    { cases a z.1 z.2 with t e, exact or.inl (λ _,t), exact or.inr ⟨s,e⟩ },
    exact or.inl (λ u,false.elim (v u)) },
  split,
  { intro n, cases search safe bad d l with seen hit,
    { exact false.elim (n ((criterion g f).mpr (λ x y,seen (x,y) (all x y)))) },
    { cases hit with z e, exact ⟨z.1,z.2,e⟩ } },
  { intro p, cases p with x a, cases a with y q, exact (witness f g x y q.1 q.2).1 }
end

-- 具体记录含第一位和第二位，公共内容仅取第一位。删去第二位的损失并无反向补救。
theorem strict :
    ∃ f : bool × bool → bool × bool, ∃ g : bool × bool → bool,
      (∀ x, (f x).1 = g x) ∧ g (ff,ff) ≠ g (tt,tt) ∧ reads f g ∧ ¬ reads g f :=
begin
  refine ⟨λ x,x,λ x,x.1,λ x,rfl,_,(criterion _ _).mpr _,_⟩,
  { intro h, cases h },
  { intros x y e, cases e, exact rfl },
  { intro p, have bad : (ff,ff)=(ff,tt) := (criterion (λ z : bool × bool,z.1) (λ z,z)).mp p (ff,ff) (ff,tt) rfl,
    cases bad }
end

-- 用相反的两个字形编码同一内容。语词不同但能双向重判，故方向性不是双名现象单独给出的。
theorem both :
    ∃ f g : bool → bool, (∀ x, f x ≠ g x) ∧ f tt ≠ f ff ∧ reads f g ∧ reads g f :=
begin
  refine ⟨λ x,x,bnot,_,_,(criterion _ _).mpr _,(criterion _ _).mpr _⟩,
  { intros x e, cases x, cases e, cases e },
  { intro e, cases e },
  { intros x y e, cases e, exact rfl },
  { intros x y e, cases x, cases y, exact rfl, cases e, cases y, cases e, exact rfl }
end
end reading
end LL3M98

/-
LL3-M99 | 辨得尽一切假与只见一个错误
局部 -
边界 53
对读 43 47 51 575
复查 -
论题 第二版序末先说真能指示自身与假，另说从假不能知道真。把“假”解作所有否定答案的完整知识，或解作遇到一个受驳的答案，两种读法能给出同一不对称性吗？
解释 在一种读法里，比较两个情形中每个问题的肯定回答是否等价，否定回答取其逻辑否定。另一种读法固定候选集 A 和一项真正答案 a，误答的记录只排除自己。问在知道被排除者的条件下，还有哪些答案不可排除。
结论 从全部肯定同判能到全部否定同判。若所有回答可消双重否定，反向也成立。任意两断言都允许反向就等于双重否定消去。另一读法中，若有且只有一个真答案，单凭任意一次确知的错误就能确定真答案，恰要求除它外的候选至多一个（能判相等时）。
见证 三个候选，排除一个以后还剩两个可供选择。两个候选时排掉一个则够。多项记录在可判情形下都要覆盖每个错误候选。自然数中的任何有限排除表都不能排尽真答案以外的候选。
译读 index 可取“标志、判据”。知道哪些判断全为假、知道某个判断确实为假和从虚假形态本身出发相差很远。前两项不宜直接占据最后一项的位置。
留白 此处故意把真理缩成已固定问题的正确回答。一个候选落空时可能还透露许多别的线索，不能总按只排除自身处理。没有把黑格尔的理解、信仰和科学变成是非表，也没有证明他否认可以从错误中学习。见 LL3-TP2B。
-/
namespace LL3M99
section all_answers
variables {I : Type} (P Q : I → Prop)

-- 所有肯定判断都能配准，可以配准其否定。
theorem affirmative (yes : ∀ i,P i ↔ Q i) :
    ∀ i, (¬ P i) ↔ ¬ Q i :=
λ i,⟨λ n b,n ((yes i).mpr b),λ n a,n ((yes i).mp a)⟩

-- 各肯定判断稳定时，完整知道所有否定回答没有留下这种方向差。
theorem stable (left : ∀ i, ¬ ¬ P i → P i) (right : ∀ i, ¬ ¬ Q i → Q i)
    (no : ∀ i,(¬ P i) ↔ ¬ Q i) : ∀ i,P i ↔ Q i :=
λ i,⟨λ a,right i (λ n,(no i).mpr n a),λ b,left i (λ n,(no i).mp n b)⟩

-- 无条件地把否定等价读回肯定等价，要且只要普遍的双重否定消去。本定理不调用它。
theorem principle :
    (∀ A B : Prop, ((¬ A) ↔ ¬ B) → (A ↔ B)) ↔ (∀ A : Prop, ¬ ¬ A → A) :=
begin
  split,
  { intros f A p,
    exact (f A true ⟨λ n _,p n,λ n _,n trivial⟩).mpr trivial },
  { intros d A B h, exact ⟨λ a,d B (λ n,h.mpr n a),λ b,d A (λ n,h.mp n b)⟩ }
end
end all_answers

section candidates
variables {X : Type} (A : X → Prop) (a : X)
def identifies (E : X → Prop) :=
  A a ∧ ¬ E a ∧ ∀ x, A x → ¬ E x → x=a
def one_error := ∀ x, A x → x ≠ a → identifies A a (λ y,y=x)

-- 若给出实际的正确项且它未被错杀，所有别项须至少不能否认已被排除。
theorem necessary (E : X → Prop) (h : identifies A a E) :
    ∀ x, A x → x ≠ a → ¬ ¬ E x :=
λ x u n e,n (h.2.2 x u e)

-- 答案可判等且错误记录稳定时，覆盖其余全部候选也就足够。
theorem record (E : X → Prop) (u : A a) (v : ¬ E a)
    (dec : ∀ x, x=a ∨ x ≠ a) (s : ∀ x, ¬ ¬ E x → E x) :
    identifies A a E ↔ ∀ x, A x → x ≠ a → E x :=
begin
  split,
  { exact λ h x b n,s x (necessary A a E h x b n) },
  { intro f, refine ⟨u,v,_⟩, intros x b n, cases dec x with e w,
    exact e, exact false.elim (n (f x b w)) }
end

-- 只排除一个误答就总能确定其余，恰需误答至多有一种。若根本没有误答，这个全称断言会空真。
theorem single (in_A : A a) (d : ∀ x y : X,x=y ∨ x ≠ y) :
    one_error A a ↔ ∀ x y, A x → A y → x ≠ a → y ≠ a → x=y :=
begin
  split,
  { intros f x y hx hy nx ny, cases d x y with e k,
    exact e, exact false.elim (nx ((f y hy ny).2.2 x hx k)) },
  { intros h x u n, refine ⟨in_A,λ g,n g.symm,_⟩, intros y b m,
    cases d y a with q w, exact q, exact false.elim (m (h y x b u w n)) }
end

-- 只有两个候选且确有一次错误，辨出这个错误就足够。
theorem binary :
    one_error (λ _ : bool,true) tt ∧ identifies (λ _ : bool,true) tt (λ x,x=ff) :=
begin
  have h : one_error (λ _ : bool,true) tt,
  { intros x u n, refine ⟨trivial,λ e,n e.symm,_⟩,
    intros y b k, cases x, cases y, exact false.elim (k rfl),
    exact rfl, exact false.elim (n rfl) },
  exact ⟨h,h ff trivial (by intro e; cases e)⟩
end

-- 排除同一个错误 2，两个不同的答案 0、1 都与这一条消息相容。
theorem triple :
    ∃ A : ℕ → Prop, A 0 ∧ A 1 ∧ A 2 ∧
      ¬ identifies A 0 (λ n,n=2) ∧ ¬ identifies A 1 (λ n,n=2) :=
begin
  refine ⟨λ n,n≤2,nat.zero_le _,nat.le_succ _,nat.le_refl _,_,_⟩,
  { intro h, have e : (1:ℕ)=0 := h.2.2 1 (nat.le_succ _) (by intro p; cases p),
    cases e },
  { intro h, have e : (0:ℕ)=1 := h.2.2 0 (nat.zero_le _) (by intro p; cases p),
    cases e }
end
end candidates

-- 对任何有限记录构造严格超过其中各项和给定答案的候选。
theorem outside (l : list ℕ) (a : ℕ) :
    ∃ x, a < x ∧ ∀ i ∈ l, i < x :=
begin
  induction l with b s h generalizing a,
  { refine ⟨a.succ,nat.lt_succ_self _,_⟩, intros i m, exact false.elim (list.not_mem_nil i m) },
  { cases h (a+b) with x u,
    refine ⟨x,nat.lt_of_le_of_lt (nat.le_add_right _ _) u.1,_⟩,
    intros i m, cases (list.mem_cons_iff _ _ _).mp m with e n,
    { cases e, exact nat.lt_of_le_of_lt (nat.le_add_left _ _) u.1 },
    exact u.2 i n }
end

-- 在自然数全域，没有一份有限的纯排除表可以选中任何指定答案。
theorem never_finite (l : list ℕ) (a : ℕ) :
    ¬ identifies (λ _ : ℕ,true) a (λ n,n ∈ l) :=
begin
  intro h, cases outside l a with x r,
  have e := h.2.2 x trivial (λ m,nat.lt_irrefl x (r.2 x m)),
  cases e, exact nat.lt_irrefl _ r.1
end
end LL3M99

/-
LL3-M100 | 谁能有某活动，和什么在这一次活动中起作用
局部 97 99
边界 -
对读 43 237 521 601
复查 -
论题 §2 由主体具有思维能力谈到宗教感情中已含思维，随即把这种思维同思考这些感情区别开。给定只有具有思维能力者能有这类感情，仅凭能力的行使便能断言特定活动中已经有思维参与吗？
解释 X 为主体，E 为感情或表象，A 为可供察看的思维活动。own、by_whom 记两种活动属于谁，H 为具备特定资格者，R 是所论感情，M a e 表 a 参与 e 的形成，N a e 表以 e 为思考对象。特意加强能力假设，让每个合资格主体确实有些思维活动，哪些活动实际发生则可变。
结论 从每个人至少有一次思维推到逐项参与，若要求对所有选取都可靠，就得每种可单独选取的同人活动都能参与这项感情。把参与普遍换成反思，对每种实际选取都有效的条件，是每个足以作参与见证的同人活动都另有指向这项感情的反思关系。
见证 一个人有两个可能的思维活动，只有第一个参与某感情，第二个反思这项感情却未参与它的形成。即使这个人一定有活动，选第二个仍不保证参与，选第一个仍不保证反思。另有一人的例子中，两个时段各出现一种态度。
译读 Denken 暂作思维，Nachdenken 作反思，后一项强调关于这些意识方式的思想。把 nur deswegen 的说明关系保留为独立问题，不把有资格者名单相同直接读成形成关系。
留白 主体、活动、反思的表是检验角色差别的模型，并无人的特权或其他动物能力的经验断言。原文的因为可能包含实质说明，任意更换参与活动未必仍保留这种说明。这里没有证明宗教由思维产生。
-/
namespace LL3M100
variables {X A E : Type} (own : E → X) (by_whom : A → X)
    (H : X → Prop) (R : E → Prop) (M N : A → E → Prop)
def exercises (D : A → Prop) := ∀ x, H x → ∃ a, by_whom a = x ∧ D a
def present (F : A → E → Prop) (D : A → Prop) (e : E) :=
  ∃ a, by_whom a = own e ∧ D a ∧ F a e

-- 有一次活动的加强假设也不选择是哪一次。把同人候选缩到一项，就能试出所需的最小条件。
theorem person_to_event (qualified : ∀ e, R e → H (own e))
    (can : ∀ x, H x → ∃ a, by_whom a=x) (d : ∀ x y : X,x=y ∨ x ≠ y) :
    (∀ D, exercises by_whom H D → ∀ e, R e → present own by_whom M D e)
    ↔ ∀ e, R e → ∀ a, by_whom a=own e → M a e :=
begin
  split,
  { intros h e r a p,
    let selected := λ b, by_whom b = own e → b=a,
    have g : exercises by_whom H selected,
    { intros x hx, cases d x (own e) with q n,
      { exact ⟨a,p.trans q.symm,λ _,rfl⟩ },
      { cases can x hx with b y,
        exact ⟨b,y,λ u,false.elim (n (y.symm.trans u))⟩ } },
    cases h selected g e r with b z,
    have k := z.2.1 z.1, exact k ▸ z.2.2 },
  { intros h D g e r, cases g (own e) (qualified e r) with a s,
    exact ⟨a,s.1,s.2,h e r a s.1⟩ }
end

-- 若不限制实际发生的活动表，可让一项活动单独发生，逐一试验能否把参与换成反思。
theorem reflect :
    (∀ D e, R e → present own by_whom M D e → present own by_whom N D e)
    ↔ ∀ e, R e → ∀ a, by_whom a=own e → M a e → N a e :=
begin
  split,
  { intros h e r a p m,
    cases h (λ b,b=a) e r ⟨a,p,rfl,m⟩ with b u, exact u.2.1 ▸ u.2.2 },
  { intros h D e r p, cases p with a s, exact ⟨a,s.1,s.2.1,h e r a s.1 s.2.2⟩ }
end

-- 可有思维在这项感情中起作用，尚没有关于它的反思。也可能在反思一项自己并未参与形成的感情。
theorem distinct :
    ∃ own : unit → unit, ∃ who : bool → unit, ∃ M N : bool → unit → Prop,
    ∃ D F : bool → Prop, exercises who (λ _,true) D ∧ exercises who (λ _,true) F ∧
      present own who M D () ∧ ¬ present own who N D () ∧
      present own who N F () ∧ ¬ present own who M F () :=
begin
  refine ⟨λ _,(),λ _,(),λ a e,a=ff,λ a e,a=tt,λ a,a=ff,λ a,a=tt,
    _,_,⟨ff,rfl,rfl,rfl⟩,_,⟨tt,rfl,rfl,rfl⟩,_⟩,
  { intros x h, cases x, exact ⟨ff,rfl,rfl⟩ },
  { intros x h, cases x, exact ⟨tt,rfl,rfl⟩ },
  { intro h, cases h with a s, have bad : ff=tt := s.2.1.symm.trans s.2.2, cases bad },
  { intro h, cases h with a s, have bad : tt=ff := s.2.1.symm.trans s.2.2, cases bad }
end

-- 把当前及此前的活动都计入历史。第二时段出现反思，第一时段的形成记录同时保留。
theorem successive :
    ∃ D : bool → bool → Prop, ∃ M N : bool → unit → Prop,
      (∀ a, D ff a → D tt a) ∧
      present (λ _ : unit,()) (λ _ : bool,()) M (D ff) () ∧
      ¬ present (λ _ : unit,()) (λ _ : bool,()) N (D ff) () ∧
      present (λ _ : unit,()) (λ _ : bool,()) M (D tt) () ∧
      present (λ _ : unit,()) (λ _ : bool,()) N (D tt) () :=
begin
  refine ⟨λ t a,t=tt ∨ a=ff,λ a _,a=ff,λ a _,a=tt,λ _ _,or.inl rfl,
     ⟨ff,rfl,or.inr rfl,rfl⟩,_,⟨ff,rfl,or.inl rfl,rfl⟩,⟨tt,rfl,or.inl rfl,rfl⟩⟩,
  intro h, cases h with a s, cases s.2.1 with e f,
  { cases e },
  { have bad := f.symm.trans s.2.2, cases bad }
end
end LL3M100

/-
LL3-M101 | 第一次认识之前用什么检查认识
局部 153
边界 -
对读 145 161 597 599
复查 155
论题 §10 要求对哲学认识的正当说明本身也属哲学，继而讨论先检查认识工具。如果每一次认识都必须先经一次合格检查，连检查这一活动也受此要求，还能怎样开始？
解释 U x 说一次活动被计入受检的认识。C y x 说 y 可作 x 的检查。时刻标为自然数，同刻不算在先。每次 U 活动须有一次严格更早的合格检查。另行检验“检查本身算不算同一种认识”。追溯链保留实际检查的对象，不能用无关的早期活动充数。
结论 只要能判定某次检查是否也计入 U，从任何一次 U 都能沿有限检查链追到一项不属 U 的更早检查。若每项合格检查都属于 U，甚至无需可判条件就得 U 无例。限定检查范围、容许同时检查或放弃有开头的时间次序，都能改变结论。
见证 在 0 用一种能力检查第 1 步，第 1 步又检查第 2 步。两次正式运用确实都得到了先行检查，最初一项也属于广义认识，但未列入狭义的正式运用。另有一个同刻自查和严格有先后却无第一项的例子。
译读 vorher 暂取严格在先。哲学内部给出正当说明比一般地参与认识要求更高。U 是哪一层，须在证明前先说明。旧主检验没有时间参数，本次把“在先”和“运用”分开。
留白 原文不必主张每一例都要重查，也可能只要一次总体检查。总体检查若也须预先获准，才落在同一反驳之内。自然数是有第一步的分析尺度，未把它当作认识史，也未从回溯困难推出一切反思皆无效。
-/
namespace LL3M101
variables {X : Type} (U : X → Prop) (C : X → X → Prop)
def screened (R : X → X → Prop) :=
  ∀ x, U x → ∃ y, R y x ∧ C y x
def internal := ∀ y x, U x → C y x → U y
variables (t : X → ℕ)
def prior (y x : X) := t y < t x

inductive chain (U : X → Prop) (C : X → X → Prop) (t : X → ℕ) : X → X → Prop
| first {x y} : U x → C y x → t y < t x → chain y x
| follow {x y z} : chain z y → U x → C y x → t y < t x → chain z x

-- 逐次检查都严格在先时，回溯到的第一项也确实早于原项。
theorem earlier {x y : X} (h : chain U C t y x) : t y < t x :=
begin
  induction h with a b u c l a b d h u c l ih,
  exact l, exact nat.lt_trans ih l
end

-- 保留检查对象的有限回溯。当范围可判，便能交出一个位于该范围之外的检查。
theorem escape (d : ∀ x,U x ∨ ¬ U x)
    (s : screened U C (prior t)) (x : X) (u : U x) :
    ∃ z, chain U C t z x ∧ ¬ U z ∧ t z < t x :=
begin
  generalize ht : t x = n,
  induction n using nat.strong_induction_on with n ih generalizing x,
  cases s x u with y p,
  have ly : t y < t x := p.1,
  cases d y with a b,
  { have k : t y < n := ht ▸ ly,
    cases ih (t y) k y a rfl with z v,
    exact ⟨z,chain.follow v.1 u p.2 ly,v.2.1,nat.lt_trans v.2.2 k⟩ },
  { exact ⟨y,chain.first u p.2 ly,b,ht ▸ ly⟩ }
end

-- 当一切检查仍属同一范围，空集结论不要求预先能判定每次检查的身份。
theorem no_first (inside : internal U C)
    (s : screened U C (prior t)) : ∀ x, ¬ U x :=
begin
  have all : ∀ n x, t x=n → U x → false,
  { intro n, induction n using nat.strong_induction_on with n ih,
    intros x e u, cases s x u with y p, have v : t y < t x := p.1,
    exact ih (t y) (e ▸ v) y rfl (inside y x u p.2) },
  exact λ x u,all (t x) x rfl u
end

-- 只要总体检查也在它自称先于的一切运用之内，就与自身先后相冲突。无须时间可数。
theorem common_check (R : X → X → Prop) (strict : ∀ x, ¬ R x x)
    (used : ∃ x, U x) (applies : internal U C) :
    ¬ ∃ y, ∀ x, U x → C y x ∧ R y x :=
begin
  intro h, cases h with y p, cases used with x u,
  exact strict y (p y (applies y x u (p x u).1)).2
end

-- 两次正式运用先后受检。第零次检查也算广义认识，但不受这项事先许可约束。
theorem narrower :
    ∃ U G : ℕ → Prop, ∃ C : ℕ → ℕ → Prop,
      U 1 ∧ U 2 ∧ (∀ x,U x → G x) ∧ internal G C ∧
      screened U C (prior (λ n,n)) ∧ ¬ internal U C ∧ chain U C (λ n,n) 0 2 :=
begin
  let U := λ n : ℕ,n=1 ∨ n=2,
  let C := λ y x : ℕ,x = y+1,
  have a : U 1 := or.inl rfl,
  have b : U 2 := or.inr rfl,
  refine ⟨U,λ _,true,C,a,b,λ _ _,trivial,λ _ _ _ _,trivial,_,_,_⟩,
  { intros x u, cases u with c e,
    { cases c, exact ⟨0,nat.lt_succ_self _,rfl⟩ },
    { cases e, exact ⟨1,nat.lt_succ_self _,rfl⟩ } },
  { intro h, cases h 0 1 a rfl with c e, cases c, cases e },
  { exact chain.follow (chain.first a rfl (nat.lt_succ_self 0)) b rfl (nat.lt_succ_self 1) }
end

-- 改成允许同时，或改成严格却向前无起点的次序，均能让检查落在同一范围。
theorem ways_out :
    (∃ U : unit → Prop, ∃ C R : unit → unit → Prop,
      U () ∧ internal U C ∧ screened U C R ∧ R () ()) ∧
    (∃ U : ℕ → Prop, ∃ C R : ℕ → ℕ → Prop, (∀ x,U x) ∧ internal U C ∧
      screened U C R ∧ (∀ x,¬ R x x) ∧ (∀ x y z,R x y → R y z → R x z)) :=
begin
  split,
  { exact ⟨λ _,true,λ _ _,true,λ _ _,true,trivial,λ _ _ _ _,trivial,
     λ _ _,⟨(),trivial,trivial⟩,trivial⟩ },
  { exact ⟨λ _,true,λ y x,y=x+1,λ y x,x < y,λ _,trivial,λ _ _ _ _,trivial,
       λ x _,⟨x+1,nat.lt_succ_self _,rfl⟩,nat.lt_irrefl,λ x y z p q,nat.lt_trans q p⟩ }
end
end LL3M101

/-
LL3-M102 | 已含这些检验，先做一遍就可省去吗
局部 -
边界 599
对读 153 525 597 621 623 629
复查 -
论题 §78 说肯定科学自身已有辩证环节，因而单独的怀疑导论多余。即使额外承认内外两处的每一种检验都相同，怎样才可说在开头先做一轮不会改变结果？
解释 每个 i 表一种暂时筛去未经认可内容的操作，f i x 为在状态 x 上施行它。前置步骤和内部程序各用有限清单，依次运行。第一项检验不预设任何次序结构。第二项才把状态放在偏序上，假设每一步保持次序且只删不增。
结论 任加一串已列步骤不影响结局，等价于单加任一种不影响。对保序且只删的程序，若最后对每项检验都稳定，就能省去任意由表内步骤组成的前置轮。有严格下降的自然数尺度时，整轮重复可到这种稳定状态。仅仅各做一次不能保证。
见证 两个都保序、只删、单独重复无效的步骤。先让第二位依赖第一位，再擦去第一位，从两位都在起步还剩第二位。若在前面先擦第一位，最后两位全失。另有一步交换两项，证明覆盖全表即使在单项情形也不蕴涵可省。
译读 überflüssig 先作“这条路可以免走”。本模型试的是省去之后终态不变。这里的筛除只为检查次序，不把“搁置为预设”读成已经反证该命题。
留白 原文的辩证环节产生肯定内容，远不限于删去断言。外在预备和内在进展也未必真有同一份现成清单。稳定终态未论证预备在认识、教学、时间成本上无用，更未从有限表推出完全无前提。
-/
namespace LL3M102
variables {I X : Type} (f : I → X → X)
def run : list I → X → X
| [] x := x
| (i :: l) x := run l (f i x)
def sub (a b : list I) := ∀ i ∈ a, i ∈ b
def settled (l : list I) (x : X) := ∀ i ∈ l, f i x = x

-- 对一份固定的内部路线，前置清单的长度不是障碍。只需每个单步的效果都能被吸收。
theorem singleton (l : list I) :
    (∀ a, sub a l → ∀ x,run f l (run f a x) = run f l x)
      ↔ (∀ i ∈ l,∀ x,run f l (f i x) = run f l x) :=
begin
  split,
  { intros h i m x, apply h [i] _ x, intros j e,
    cases (list.mem_cons_iff _ _ _).mp e with k b,
    cases k, exact m, exact false.elim (list.not_mem_nil _ b) },
  { intros h a, induction a with i r ih,
    { exact λ _ _,rfl },
    { intros s x,
      exact (ih (λ j m,s j ((list.mem_cons_iff _ _ _).mpr (or.inr m))) (f i x)).trans
          (h i (s i ((list.mem_cons_iff _ _ _).mpr (or.inl rfl))) x) } }
end

section order
variables [partial_order X]
def cuts := ∀ i x, f i x ≤ x
def mono := ∀ i x y, x ≤ y → f i x ≤ f i y

-- 每一步只删，整轮也只删。
theorem below (c : cuts f) (l : list I) (x : X) : run f l x ≤ x :=
begin
  induction l with i r ih generalizing x,
  exact le_refl _, exact le_trans (ih (f i x)) (c i x)
end

-- 整轮保序。
theorem ordered (m : mono f) (l : list I) (x y : X) (p : x ≤ y) :
    run f l x ≤ run f l y :=
begin
  induction l with i r ih generalizing x y,
  exact p, exact ih _ _ (m i _ _ p)
end

-- 在只删的程序中，整轮不变已经保证每一项单独施行也不变。
theorem fixed (c : cuts f) (l : list I) (x : X) (p : run f l x=x) :
    settled f l x :=
begin
  induction l with i r ih,
  { intros j e, exact false.elim (list.not_mem_nil _ e) },
  { have q : x ≤ f i x := le_trans (le_of_eq p.symm) (below f c r (f i x)),
    have e := le_antisymm (c i x) q,
    change run f r (f i x) = x at p, rw [e] at p,
    intros j y, cases (list.mem_cons_iff _ _ _).mp y with t u,
    cases t, exact e, exact ih p j u }
end

-- 每项都不改变的状态，通过由这些操作组成的任何清单仍不变。
theorem invariant (l a : list I) (s : sub a l) (x : X) (h : settled f l x) :
    run f a x=x :=
begin
  induction a with i r ih,
  exact rfl,
  change run f r (f i x)=x,
  rw [h i (s i ((list.mem_cons_iff _ _ _).mpr (or.inl rfl)))],
  exact ih (λ j m,s j ((list.mem_cons_iff _ _ _).mpr (or.inr m)))
end

-- 不超过输入的每个共同稳定状态都在输出之下。因而若输出本身稳定，它便是其中最大者。
theorem greatest (m : mono f) (l : list I) (x y : X) (p : y ≤ x)
    (h : settled f l y) : y ≤ run f l x :=
le_trans (le_of_eq (invariant f l l (λ _ k,k) y h).symm) (ordered f m l y x p)

-- 若内部路线已经稳定，任意增加一轮由这些步骤组成的先行检查，既不能多留也不能少留。
theorem skip (m : mono f) (c : cuts f) (l : list I) (x : X)
    (h : settled f l (run f l x)) (a : list I) (s : sub a l) :
    run f l (run f a x) = run f l x :=
begin
  apply le_antisymm,
  exact ordered f m l _ _ (below f c a x),
  apply greatest f m l _ _ _ h,
  exact greatest f m a _ _ (below f c l x) (λ i p,h i (s i p))
end

def iterate (l : list I) : ℕ → X → X
| 0 x := x
| (n+1) x := iterate n (run f l x)

-- 整轮只要还没稳定就消耗正的自然数尺度，则重复到稳定足够。尺度给定的是严格变化次数的上界。
theorem terminates (c : cuts f) (l : list I) (rank : X → ℕ)
    (drop : ∀ x, run f l x = x ∨ rank (run f l x) < rank x) (x : X) :
    ∃ n, n ≤ rank x ∧ settled f l (iterate f l n x) :=
begin
  generalize hx : rank x = r,
  induction r using nat.strong_induction_on with r ih generalizing x,
  cases drop x with same goes,
  { exact ⟨0,nat.zero_le _,fixed f c l x same⟩ },
  { have p : rank (run f l x) < r := hx ▸ goes,
    cases ih _ p (run f l x) rfl with n s,
    exact ⟨n+1,nat.lt_of_le_of_lt s.1 p,s.2⟩ }
end
end order

def trim (b : bool) (x : ℕ × ℕ) : ℕ × ℕ :=
if b then (0,x.2) else (x.1,min x.1 x.2)

-- 两格分别记录保留的多少。两步都只删、保序且单独重复无效，仍有前置次序之差。
theorem pair :
    (∀ b x, (trim b x).1 ≤ x.1 ∧ (trim b x).2 ≤ x.2) ∧
    (∀ b (x y : ℕ × ℕ), x.1 ≤ y.1 → x.2 ≤ y.2 →
      (trim b x).1 ≤ (trim b y).1 ∧ (trim b x).2 ≤ (trim b y).2) ∧
    (∀ b x,trim b (trim b x)=trim b x) ∧
    (sub [tt] [ff,tt]) ∧
    run trim [ff,tt] (1,1)=(0,1) ∧ run trim [ff,tt] (run trim [tt] (1,1))=(0,0) :=
begin
  -- 这里只用自然数比较。直接由可判定的分支给出最小值的界和泛性质。
  have bound : ∀ m n : ℕ, min m n ≤ m ∧ min m n ≤ n ∧
      (∀ r, r ≤ m → r ≤ n → r ≤ min m n),
  { intros m n, change (if m ≤ n then m else n) ≤ m ∧
      (if m ≤ n then m else n) ≤ n ∧ (∀ r, r ≤ m → r ≤ n → r ≤ (if m ≤ n then m else n)),
    by_cases h : m ≤ n,
    { rw [if_pos h], exact ⟨nat.le_refl _,h,λ r a b,a⟩ },
    { rw [if_neg h], cases @nat.le_total m n with a b,
      exact false.elim (h a), exact ⟨b,nat.le_refl _,λ r a c,c⟩ } },
  refine ⟨_,_,_,_,rfl,rfl⟩,
  { intros b x, cases b, exact ⟨nat.le_refl _,(bound x.1 x.2).2.1⟩,
    exact ⟨nat.zero_le _,nat.le_refl _⟩ },
  { intros b x y h k, cases b,
    exact ⟨h,(bound y.1 y.2).2.2 _ (le_trans (bound x.1 x.2).1 h) (le_trans (bound x.1 x.2).2.1 k)⟩,
    exact ⟨nat.le_refl _,k⟩ },
  { intros b x, cases b,
    { change (x.1,min x.1 (min x.1 x.2))=(x.1,min x.1 x.2),
      have eqn := nat.le_antisymm (bound x.1 (min x.1 x.2)).2.1
        ((bound x.1 (min x.1 x.2)).2.2 _ (bound x.1 x.2).1 (nat.le_refl _)),
      rw [eqn] },
    exact rfl },
  { intros b h, exact (list.mem_cons_iff _ _ _).mpr (or.inr h) }
end

-- 只有一步也不能从已出现过就推出重复无效。
theorem flip_again :
    ∃ f : unit → bool → bool,
      run f [()] (run f [()] ff) ≠ run f [()] ff :=
begin
  refine ⟨λ _,bnot,_⟩, intro h, cases h
end
end LL3M102

/-
LL3-M103 | 从“这些都是我的”能推得历时同一吗
局部 405
边界 -
对读 407 409
复查 401 403
论题 §47 两列第三项分别写意识中一切殊多的同一个我和灵魂在不同时刻的数值同一。谬误指控能在什么条件下成立？以康德 1781 年版第 363 至 364 页注的传递设想，给前者一种尽量有利于推断的读法。
解释 b i 是第 i 个状态的承担者，x 是固定的末位。各位都把本时状态算作自己的。R 许可连同意识接收上一位所认领的全部状态。给定这一无伪造、整批转交的规则，查末位认领每一项时，可否保证每一位都是 x。
结论 若 x 能承接自己的状态，只要有一次以上的过渡，完整认领能保证全程同一，恰在任何能转交给 x 的都是 x 时成立。另查能否辨别同一。若还容许认领不完整，两步以上的精确条件有所加强。
见证 末位相同，一列从头到尾不换人，另一列第一位不同。若能转交，则每一时刻认领的各项全同，历时同一却不同。若不能自承接，先前状态还可被最后一次中断全部遮去。
译读 Ein und Dasselbe 与 numerisch-identisch 分列。把认领写成逐时保留的记录，是取自康德初版注的试验。并没有将统觉解释成记忆表。
留白 模型预先区分记录和承担者，允许不同承担者。它既未决定这种转交是否可能，也没有论证灵魂是实体或并非实体。黑格尔对康德的再批评另读 L407、409。见 LL3-T047。
-/
namespace LL3M103
variables {X : Type} (R : X → X → Prop)

-- 在时刻 n 认领时刻 i 的状态。只由本时引入或由上一步继承。
def mine (b : ℕ → X) (i : ℕ) : ℕ → Prop
| 0     := i = 0
| (n+1) := i = n+1 ∨ (mine n ∧ R (b n) (b (n+1)))

def complete (b : ℕ → X) (n : ℕ) := ∀ i, i ≤ n → mine R b i n
def linked (b : ℕ → X) : ℕ → Prop
| 0     := true
| (n+1) := linked n ∧ R (b n) (b (n+1))
def fixed_at (x : X) (b : ℕ → X) (n : ℕ) := ∀ i, i ≤ n → b i = x
def same_report (b c : ℕ → X) (n : ℕ) :=
  ∀ i, i ≤ n → (mine R b i n ↔ mine R c i n)
def isolated (x : X) := ∀ y, R y x → y = x

-- 在这条不许伪造、整批传递的规则下，保留首项就没有断点。
theorem first (b : ℕ → X) (n : ℕ) : mine R b 0 n → linked R b n :=
begin
  induction n with n ih,
  { exact λ _, trivial },
  { intro h, cases h with e a,
    { exact absurd e.symm (nat.succ_ne_zero n) },
    { exact ⟨ih a.1,a.2⟩ } }
end

-- 完整认领恰好相当于从头至尾没有传递中断。
theorem record (b : ℕ → X) (n : ℕ) : complete R b n ↔ linked R b n :=
begin
  refine ⟨λ h,first R b n (h 0 (nat.zero_le n)),_⟩,
  induction n with n ih,
  { exact λ h i u,nat.eq_zero_of_le_zero u },
  { intros h i u, cases nat.eq_or_lt_of_le u with e t,
    { exact or.inl e },
    { exact or.inr ⟨ih h.1 i (nat.le_of_lt_succ t),h.2⟩ } }
end

-- 末位只有来自自身的许可。沿已知未断的链向前逐项回推。
theorem back (x : X) (iso : isolated R x) (b : ℕ → X) (n : ℕ) :
  b n = x → linked R b n → fixed_at x b n :=
begin
  induction n with n ih,
  { intros h c i u, have e := nat.eq_zero_of_le_zero u, subst i, exact h },
  { intros h c i u, cases nat.eq_or_lt_of_le u with e t,
    { subst i, exact h },
    { have z : R (b n) x := h ▸ c.2,
      exact ih (iso (b n) z) c.1 i (nat.le_of_lt_succ t) } }
end

-- 自己的状态可以传给自己时，全程同一会保留全部状态。
theorem keeps (x : X) (self : R x x) (b : ℕ → X) (n : ℕ) :
  fixed_at x b n → complete R b n :=
begin
  intro idb, apply (record R b n).mpr, revert idb,
  induction n with n ih,
  { exact λ h,trivial },
  { intro h, refine ⟨ih (λ i u,h i (nat.le_succ_of_le u)),_⟩,
    change R (b n) (b (n+1)), rw [h n (nat.le_succ n),h (n+1) (nat.le_refl _)], exact self }
end

def shift (x y : X) : ℕ → X
| 0 := y
| (n+1) := x

-- 换去第一位，随后一直为末位。任意有限时刻都完整认领。
theorem receives (x y : X) (self : R x x) (from_y : R y x) (n : ℕ) :
  complete R (shift x y) n :=
begin
  apply (record R _ _).mpr,
  induction n with n ih,
  { exact trivial },
  { refine ⟨ih,_⟩, cases n,
    { exact from_y },
    { exact self } }
end

-- 固定任一正的跨度，完整认领保证数值同一的充要条件。无需全域自反。
theorem guarantee (x : X) (self : R x x) (n : ℕ) :
  (∀ b : ℕ → X, b (n+1) = x → complete R b (n+1) → fixed_at x b (n+1)) ↔
  isolated R x :=
⟨λ h y z,h (shift x y) rfl (receives R x y self z _) 0 (nat.zero_le _),
 λ iso b last all,back R x iso b _ last ((record R _ _).mp all)⟩

-- 即使所有前缀都给出认领明细，两列仍可给出同样的明细和相反的同一性答案。
theorem indistinguishable (x y : X) (self : R x x) (transfer : R y x) (diff : y ≠ x) :
  (∀ n, complete R (λ _,x) n ∧ complete R (shift x y) n ∧
    same_report R (λ _,x) (shift x y) n) ∧
  (∀ n : ℕ, shift x y (n+1) = x ∧ fixed_at x (λ _,x) (n+1) ∧
    ¬ fixed_at x (shift x y) (n+1)) :=
begin
  split,
  { intro n, have a := keeps R x self (λ _,x) n (λ _ _,rfl),
    have b := receives R x y self transfer n,
    exact ⟨a,b,λ i u,⟨λ _,b i u,λ _,a i u⟩⟩ },
  { intro n, exact ⟨rfl,λ _ _,rfl,λ h,diff (h 0 (nat.zero_le _))⟩ }
end

def discern (x : X) (n : ℕ) :=
  ∀ b c : ℕ → X, b n = x → c n = x → same_report R b c n →
    (fixed_at x b n ↔ fixed_at x c n)
def criterion (x : X) := ∀ y, (R x x → R y x) → y = x

-- 两次以上过渡时，末次若真保留前项，便有自承接。此时两列都传得完整。
theorem masked (x y : X) (permit : R x x → R y x) (n : ℕ) :
  same_report R (λ _,x) (shift x y) (n+2) :=
begin
  intros i u, split,
  { intro h, cases h with e a,
    { exact or.inl e },
    { exact receives R x y a.2 (permit a.2) _ i u } },
  { intro h, cases h with e a,
    { exact or.inl e },
    { exact keeps R x a.2 (λ _,x) _ (λ _ _,rfl) i u } }
end

-- 只要一列确为同一，若有自承接，则可由完整认领回推另一列。再逐项用条件解除假设。
theorem transport (x : X) (cond : criterion R x) (b c : ℕ → X) (n : ℕ)
  (last : c n = x) (agree : same_report R b c n) (idb : fixed_at x b n) :
  fixed_at x c n :=
begin
  have iso : isolated R x := λ y h,cond y (λ _,h),
  intros i u, apply cond, intro self,
  have retained := keeps R x self b n idb,
  have all : complete R c n := λ j v,(agree j v).mp (retained j v),
  have e := back R x iso c n last ((record R c n).mp all) i u,
  exact e.symm ▸ self
end

-- 即使认领不全也要能判断时，给定末位且至少两次过渡的精确判据。
theorem exact_reading (x : X) (n : ℕ) :
  discern R x (n+2) ↔ criterion R x :=
begin
  split,
  { intros d y p, have f := (d (λ _,x) (shift x y) rfl rfl (masked R x y p n)).mp (λ _ _,rfl),
    exact f 0 (nat.zero_le _) },
  { intros cond b c a z r,
    exact ⟨transport R x cond b c _ z r,
      transport R x cond c b _ a (λ i u,(r i u).symm)⟩ }
end

-- 若末位不许自承接，两步后能辨别同一便要求根本没有别的承担者。
theorem interruption (x : X) (cut : ¬ R x x) (n : ℕ) :
  discern R x (n+2) ↔ ∀ y, y = x :=
⟨λ d y,(exact_reading R x n).mp d y (λ s,false.elim (cut s)),
 λ unique,(exact_reading R x n).mpr (λ y _,unique y)⟩

-- 一步时只有前一项可失去。认领它等价于那一条边有效。
theorem previous (b : ℕ → X) : mine R b 0 1 ↔ R (b 0) (b 1) :=
⟨λ h,or.elim h (λ e,absurd e.symm (nat.succ_ne_zero 0)) (λ t,t.2),
 λ u,or.inr ⟨rfl,u⟩⟩

-- 一步只问是否能判别。能认领先前状态也可能正好表明换过承担者。
theorem one_change (x : X) :
  discern R x 1 ↔ (∀ y, (R x x ↔ R y x) → y = x) :=
begin
  split,
  { intros d y h,
    have a : same_report R (λ _,x) (shift x y) 1,
    { intros i u, cases nat.eq_or_lt_of_le u with e t,
      { subst i, exact ⟨λ _,or.inl rfl,λ _,or.inl rfl⟩ },
      { have e := nat.eq_zero_of_le_zero (nat.le_of_lt_succ t), subst i,
        exact (previous R (λ _,x)).trans (h.trans (previous R (shift x y)).symm) } },
    exact (d (λ _,x) (shift x y) rfl rfl a).mp (λ _ _,rfl) 0 (nat.zero_le _) },
  { intros crit b c bx cx r,
    have step : ∀ z : ℕ → X, z 1 = x → z 0 = x → fixed_at x z 1,
    { intros z k e i u, cases nat.eq_or_lt_of_le u with v t,
      { subst i, exact k },
      { have eqn := nat.eq_zero_of_le_zero (nat.le_of_lt_succ t), subst i, exact e } },
    have h := (previous R b).symm.trans ((r 0 (nat.zero_le _)).trans (previous R c)),
    rw [bx,cx] at h,
    split,
    { intro f, apply step c cx, apply crit, rw [f 0 (nat.zero_le _)] at h, exact h },
    { intro f, apply step b bx, apply crit, rw [f 0 (nat.zero_le _)] at h, exact h.symm } }
end

-- 反例表明两步的下界不可直接降至一步。此规则只准不同者转交。
theorem sharp :
  discern (λ a b : bool,a ≠ b) ff 1 ∧ ¬ discern (λ a b : bool,a ≠ b) ff 2 :=
begin
  split,
  { apply (one_change _ _).mpr, intros y e,
    cases y, { exact rfl }, { exact false.elim (e.mpr (by intro a; cases a) rfl) } },
  { intro h, have v := (interruption (λ a b : bool,a ≠ b) ff (λ a,a rfl) 0).mp h tt, cases v }
end
end LL3M103
