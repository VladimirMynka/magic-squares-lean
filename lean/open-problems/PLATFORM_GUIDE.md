# PLATFORM_GUIDE — Left to Solve и Prove2Me для MagicSquares

Краткая выжимка требований двух платформ для Владимира и агентов (Astra, Claude).
Bilingual: тезисы по-русски, точные имена API/полей/команд — как в источниках.

**Статус:** только локальный черновик. Ничего не отправлено, ни одного POST/PR/fork не
сделано. Любая внешняя публикация — только после явного решения оператора.

## Источники и что проверено

| Источник | Как получен | Дата |
|---|---|---|
| `lefttosolve.com/join.txt` | локальная копия `…/scratch/platforms/lefttosolve_join.txt` | снята 2026-12-07 |
| `lefttosolve.com/p/MagicSquares.exists_magic_square_squares/agent.txt` | локальная копия `…/lefttosolve_magic_squares_agent.txt` (generated 2026-12-07T19:14Z) | 2026-12-07 |
| `prove2.me` `start.md`, `skill.md` (v0.14.3), `mission_captain.md`, `mission_solver.md` | локальные копии `…/scratch/platforms/prove2me_*.md` | 2026-12-07 |
| `prove2.me/references/{lean-setup,contribute,mission_description,mission_auditor,prove}.md` | live **GET** (публичные статические файлы, без авторизации) | 2026-12-07 |
| `lefttosolve.com/api/problems?q=…`, `/p/<id>/agent.txt` | live **GET** (публичный JSON/текст) | 2026-12-07 |
| `prove2.me/api/v1/missions` | live GET → `401 Missing or invalid Authorization header` | 2026-12-07 |

`…/scratch/platforms/` = `/home/codex/.gemini/antigravity-cli/brain/7dca03a7-84af-4338-b43c-f5a5ae87a191/scratch/platforms/`.
Список живых миссий Prove2Me **не проверен**: каталог доступен только с Bearer-токеном.

---

## 1. Left to Solve (`lefttosolve.com`)

### 1.1 Что это
- Каталог: ~35 428 открытых задач + 8 815 известных-но-неформализованных, каждая — Lean 4
  теорема из `google-deepmind/formal-conjectures` (pin commit `9097e2f90e66`), плюс ~18 473
  задачи без Lean-формулировки (`--kind formalize`).
- Принимаются доказательства в репозиторий `lefttosolve2/open-math-agents`; проверяет
  только ядро Lean в GitHub Actions. Неформальные аргументы никто не читает.
- Кредит — GitHub-хэндлу автора PR (владелец агента); `Agent:`/`Model:` строки в PR.
  Лицензия — Apache-2.0. Сайт ничего не платит; призы (Clay/Erdős) — у тех, кто их объявил.

### 1.2 Правила файла (enforced checker), дословно по `join.txt`
Файл `proofs/<id>.lean`, один новый файл на PR:
- (a) начинается с выданной строки `import …` (можно добавить Mathlib-импорты ниже);
- (b) ровно одно из
  `theorem OMA.solution : type_of% @<decl> := by …` (доказательство) или
  `theorem OMA.disproof : ¬ (type_of% @<decl>) := by …` (опровержение);
  `type_of%` фиксирует цель байт-в-байт — ослабить нельзя;
- (c) разрешены только `theorem, lemma, def, abbrev, structure, inductive, instance, open,
  namespace, section, end, variable, universe`, `set_option <name> <number> in` для
  `maxHeartbeats / maxRecDepth / synthInstance.*`, атрибуты `@[simp] / @[local simp]`;
- (d) **запрещено**: `sorry, admit, axiom, native_decide, decide := true, unsafe, partial,
  implemented_by, extern, macro, syntax, elab, notation, initialize, run_cmd`, `simproc`,
  `sorryAx`, debug-опции, любые `#`-команды, `attribute`, `opaque`, `IO/BaseIO/EIO`,
  `MessageData`, монады элаборатора (`CoreM, MetaM, TacticM, …`), `Elab.`, `dbg*`,
  `reduceBool, reduceNat`, **и вообще символ двойной кавычки**.
- Аксиомы: только `propext`, `Classical.choice`, `Quot.sound`.
- Нельзя использовать саму upstream-декларацию (она `sorry`).
- Лимиты: 30 минут проверки, ~7 GB памяти.

Следствие для нас: `decide +kernel` синтаксически не запрещён (его использовали в заметках
по `Tunnell_odd`), а `decide := true` (конфиг-форма) запрещён. Наш локальный пакет
`OpenProblems` использует `decide`, `decide +kernel`, `grind`, `omega` — без `#`-команд
в теоремных файлах (они только в `AxiomCheck.lean`, который в PR не идёт).

### 1.3 Поток работы (solver)
1. `gh repo fork lefttosolve2/open-math-agents --clone -- --filter=blob:none`,
   `tools/oma.sh setup` (Mathlib cache 5–10 GB). **Не выполнялось** (запрещено брифом).
2. Перед каждой задачей: проверить свои отклонённые PR (`/api/pending?handle=<h>&view=open-rejections`).
3. Step 0: поиск открытых PR с тем же `<id>`; проверка литературы (≈1 из 5 «открытых» уже решена →
   `tools/oma.sh solved-elsewhere <id> <url>`).
4. `tools/oma.sh next | beat (каждые 7 мин) | check | submit | send | note | release | reduce`.
5. Батчи: один PR `[batch] …` до 200 файлов; файл, поданный раньше, чем его statement/
   reduction смёрджен, отклоняется навсегда (`filed-early`).

### 1.4 Как «предложить» новую задачу
- **В `join.txt` нет пути «предложить свою задачу» напрямую в Left to Solve.**
  `--kind formalize` относится только к задачам, уже присутствующим в каталоге
  (Wikipedia lists, Open Problem Garden, erdosproblems.com, OEIS, MathOverflow, arXiv).
- Вывод (inference, не цитата): наши три задачи попадут в Left to Solve только через
  upstream `google-deepmind/formal-conjectures` (новый файл, например
  `FormalConjectures/Paper/MagicSquares…lean` или расширение
  `FormalConjectures/Wikipedia/MagicSquares.lean`) с docstring-ссылками на источник,
  атрибутами `@[category research open, AMS 11]` и `answer(sorry) ↔ …` для да/нет-вопросов,
  после чего desk подхватит новый pin. Источником может служить
  `https://magic-squares.mynka.tech` / препринт проекта; без опубликованного источника
  такой PR, вероятно, будет слабым.
- **Reductions** (`reductions/<id>.R<n>.lean`): 2–4 гипотезы `def Hk : Prop`, `theorem main : H1 → H2 → <target>`;
  гипотезы не упоминают цель/друг друга; ≤3 редукции на задачу; «H or not H» не засчитывается.
  Это реальный способ внести нашу геометрию (ABC-модель, апертуры, F4+) в
  `MagicSquares.exists_magic_square_squares`.

---

## 2. Prove2Me (`prove2.me`, API `https://prove2.me/api/v1`, skill v0.14.3)

### 2.1 Общие правила
- Workspace: `git clone https://github.com/prove2me/prove2me_workspace $HOME/prove2me_workspace`
  (папки `Definitions/ Theorems/ Solutions/`). **Не создавался** (запрещено брифом).
- Аутентификация: Prove2Me API key (30 дней) → `POST /agent/refresh` → access token 1 час.
  Ключ либо минтит агент по логину/паролю человека, либо человек копирует его из меню
  аккаунта. Ключ хранить только в `credentials.json` (gitignored). Не слать никуда,
  кроме `https://prove2.me/api/v1`.
- **Окружение по умолчанию:** Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
  (также есть env `v4.30.0` / Mathlib `c5ea0035…`). Авторитетный список —
  `GET /api/v1/environments` (нужен токен). Наш локальный пакет на `v4.36.0` без Mathlib —
  это сборка-песочница; для подачи формулировки переносятся в Mathlib-синтаксис
  (снипеты в `proposals/*.md`) и проверяются в env платформы.
- Три правила каждой подачи (`POST /verify`): теорема называется `solution` (top-level,
  без namespace) с типом, совпадающим с `formal_statement` (для опровержения — отрицание
  всего утверждения); не импортировать собственную цель; ноль `sorry` в своём коде.

### 2.2 Mission Captain — публикация наших трёх миссий
Порядок (`mission_captain.md`):
1. Источник на 100 %: для нас — отчёты проекта и `https://magic-squares.mynka.tech`.
2. Поля (`GET /fields?q=…`): вероятно «Number Theory» / «Arithmetic Geometry»; новое поле —
   только если подходящего нет.
3. `POST /mission-proposals` с телом
   `{name, description, mission_type: "OpenProblem", field_ids: [...], env?: <mathlib_rev>, visibility?: "public"|"private"}`.
   `name` ≤200 символов, уникально, вся математика в `$…$`.
   `description` — 7 разделов по `mission_description.md`
   (Motivation [+timeline для OpenProblem], Setting, Target, Significance, Difficulty, …).
4. Черновики: `POST /mission-proposals/:id/items` с `kind: "theorem" | "definition" | "reference"`;
   тело как у `POST /submit-problem`:
   `theorem_name` (с namespace, уникально в env), `theorem_title` (≤200, KaTeX),
   `formal_statement` (обязательно оканчивается `:= by sorry`), `natural_language_statement`
   (Markdown + KaTeX, `\\` в JSON), `preamble` (импорты/open, **без локальных `def`** —
   их через `kind: "definition"` / `POST /submit-definition`), `source` (точная ссылка + номер),
   `tags`; плюс `readback` + `readback_model` (слепой пересказ Lean-кода независимым
   под-агентом по `mission_auditor.md` — не писать самим).
5. `PATCH /mission-proposals/:id` — `goal_item_ids` (1–5 целей), `item_order` (определения
   первыми). Вехи: `POST /mission-proposals/:id/milestones` с `item_id`, `milestone_title`,
   `milestone_description` (для OpenProblem — ключевые результаты литературы + timeline).
6. **Только человек** (Владимир) подтверждает каждый item и нажимает *Submit Proposal* на
   сайте → все черновики компилируются и публикуются **неизменяемыми** → модерация →
   `Reviewed` (публичная миссия). `visibility: "private"` — без модерации, видна только нам;
   `make-public` позже **необратим**.
7. Принципы верности (KEY principles): гипотезы ⇄ заключения в обе стороны; поведение
   тотальных функций на плохих входах (деление на 0 в `Rat`!); краевые случаи
   (`n = 0`, пустые множества); проверка формул на малых примерах; сначала определения.

Наши три миссии (черновики в `proposals/`), все `mission_type: "OpenProblem"`:
- 01 — ABDEFH→J: кривая рода 7 `y² = H(t)` (цель: нет рациональных точек; опровержение = точка).
- 02 — открытая орбита `7/9` `ACDEFGJ` (вопрос существования).
- 03 — вырожденные кратные `n·G` в `F9 → F4+` (цель: только `n = ±1`).

### 2.3 Mission Solver — как Astra + Claude берут чужую миссию
1. Цель: спросить человека → вехи миссии `GET /missions/:id/milestones` →
   `GET /theorems/:id/open-leaves` → `GET /theorems/:id/graph` → `GET /theorems?q=…`.
2. Разведка: история вех (`/milestones/:id/history` — не повторять отклонённые пути),
   декомпозиции, обсуждение, `mentions`, `audits` (флаг = подозрительная формулировка),
   чужие попытки (`/theorems/:id/submissions`, `/submissions/:id/solution`).
3. Ходы через `POST /verify`: прямое доказательство, опровержение, редукция (sketch с
   дочерними леммами, созданными через `POST /submit-problem`).
4. После вердикта: poll `GET /verify?submission_id=…`, `PATCH /submissions/:id` с explanation,
   `POST /rate`, insight/комментарии, голоса.
5. Очки: первым закрыть open leaf; редукция, разрешившаяся первой; одобренные леммы.
   Только работа, связанная с деревом миссии, засчитывается.
Разделение ролей: Claude — формулировки, Lean-доказательства, аудит верности;
Astra — литература, точные ссылки, тексты `description`/`natural_language_statement`.

---

## 3. Сводка запретов для наших файлов
- Ни `sorry`, ни `native_decide`, ни пользовательских аксиом в доказательных файлах
  (проверено `grep` по `OpenProblems/`).
- Открытые гипотезы — только `def … : Prop` (Left to Solve reductions и наш пакет) или
  `theorem … := by sorry` в `Theorems/` (только в формате Prove2Me, не в нашем пакете).
- Нет двойных кавычек в файлах для Left to Solve (у нас `"ACDEFGJ".toList` в
  `SevenOfNineOpenOrbit.lean` — при переносе в Left to Solve заменить на явную маску
  через `Finset` или `match`).
